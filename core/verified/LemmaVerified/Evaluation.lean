import LemmaVerified.Choice
import LemmaVerified.Planning
import LemmaVerified.Primitives

/-! Evaluation (`core/src/evaluation.rs`): the rule of a place, the machine, and `EvalLaw`. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks evaluation Rules

/-- The keys of a program. -/
noncomputable def allKeys (p : Program) : Universe :=
  open Classical in
  ((List.range p.parameters.val.length).toFinset.image
    (fun n => (⟨0#usize, if h : n < p.parameters.val.length then
      (exists_index p.parameters h).choose else 0#usize⟩ : Key)))

theorem allKeys_card (p : Program) : (allKeys p).card ≤ Usize.max := by
  unfold allKeys
  refine le_trans Finset.card_image_le ?_
  rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  exact p.parameters.property

theorem mem_allKeys {p : Program} {x : Usize} (h : x.val < p.parameters.val.length) :
    (⟨0#usize, x⟩ : Key) ∈ allKeys p := by
  unfold allKeys
  rw [Finset.mem_image]
  refine ⟨x.val, by simpa using h, ?_⟩
  rw [dite_eq_left h]
  have := (exists_index p.parameters h).choose_spec
  congr 1
  scalar_tac

/-- What is known of the program and the request. -/
structure Setting (p : Program) (request : Request) : Prop where
  size : Sized p
  typed : ∀ e : Usize, e.val < p.terms.val.length → Typed p e
  accepted : Accepted p request

/-- The entries of a table agree with any analyses that agree with them, in the types of their
terms. -/
theorem TableOk.at_place {p : Program} {request : Request} {U : Universe} {es : List Entry}
    {sl : List (Option Usize)} (h : TableOk p request U es sl) {i : Nat} (hi : i < es.length)
    {T : Ty} (hT : HasType p (es[i]).place.term T) : OutcomeIs (analysisOf es i).outcome T := by
  rw [analysisOf_eq (List.getElem?_eq_getElem hi)]
  exact h.typed _ (List.getElem_mem hi) T hT

/-- The operands of a term that is a walk, and its mode. -/
def walkOf : Term → Option (Mode × List Usize)
  | .Primitive _ es => some (.Strict, es.val)
  | .Junction β es => some (.Junction β, es.val)
  | _ => none

/-- The state a rule is suspended in, and goes on from. -/
def StateOk (es : List Entry) (p : Program) (e : Usize) (term : Term) : State → Prop
  | .Start => True
  | .Walk w => ∃ mode terms, walkOf term = some (mode, terms) ∧
      WalkAt mode es (terms.map (⟨0#usize, ·⟩)) w
  | .Choice c => ∃ d bs T, term = .Choose d bs ∧ HasType p e T ∧ c.«end» = none ∧
      ChoiceAt (allKeys p) T es (branchPlaces bs.val) ⟨0#usize, d⟩ c

theorem StateOk.extend {p : Program} {i : Usize} {es : List Entry} {term : Term} {s : State}
    (e : Entry) (h : StateOk es p i term s) : StateOk (es ++ [e]) p i term s := by
  cases s with
  | Start => trivial
  | Walk w => obtain ⟨mode, ts, hw, h⟩ := h; exact ⟨mode, ts, hw, h.extend e⟩
  | Choice c =>
    obtain ⟨d, bs, T, rfl, h0, h1, h2⟩ := h
    exact ⟨d, bs, T, rfl, h0, h1, h2.extend e⟩

/-- What the rule of a place does next. -/
def StepOk (p : Program) (request : Request) (t : Table) (e : Usize) (term : Term) :
    Step → Prop
  | .Need pl s => pl.frame = 0#usize ∧ pl.term.val < e.val ∧
      t.slots.val[pl.term.val]? = some none ∧ StateOk t.entries.val p e term s
  | .Done c => Wf (allKeys p) c.analysis ∧ WellTyped p e c.analysis.outcome ∧
      Ruled request t.entries.val 0#usize (reading c.analysis) c.reads.val term

variable {p : Program} {request : Request} {t : Table} {e : Usize}

/-- Operands that neither veto nor miss are values. -/
theorem values_length {ops : List Reading} (hh : (ops.filterMap Reading.hard).head? = none)
    (hm : ¬ ∃ a ∈ ops, a.isMissing) :
    ops.map Reading.outcome = (ops.filterMap Reading.value?).map Out.value := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    obtain ⟨o, K, A⟩ := a
    cases o with
    | value v =>
      simp only [List.filterMap_cons, Reading.value?, Reading.hard] at hh ⊢
      rw [List.map_cons, List.map_cons, ih hh]
      rintro ⟨a, ha, h⟩
      exact hm ⟨a, List.mem_cons_of_mem _ ha, h⟩
    | veto r =>
      cases r with
      | missing ks => exact absurd ⟨_, List.mem_cons_self, ks, rfl⟩ hm
      | computation m => simp [Reading.hard] at hh
      | user m => simp [Reading.hard] at hh

/-- The operands read have the types of their terms. -/
theorem WalkAt.typed {mode : Mode} {ps : List Place} {w : Walk}
    (hok : TableIs p request (allKeys p) t) (h : WalkAt mode t.entries.val ps w) {ts : List Ty}
    (hts : List.Forall₂ (fun pl T => HasType p pl.term T) ps ts)
    (hlen : w.reads.val.length = ps.length) :
    List.Forall₂ (fun (a : Analysis) T => OutcomeIs a.outcome T)
      (analysesOf t.entries.val w.reads.val) ts := by
  rw [List.forall₂_iff_get] at hts ⊢
  obtain ⟨hl, hg⟩ := hts
  refine ⟨by simp only [analysesOf, List.length_map]; omega, fun i h1 h2 => ?_⟩
  simp only [analysesOf, List.length_map] at h1
  simp only [analysesOf, List.get_eq_getElem, List.getElem_map]
  have hT := hg i (by omega) h2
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
  apply hok.typed e (List.mem_of_getElem? he)
  rw [hep]
  simpa using hT

/-- Operands that neither veto nor miss are values, of the types of the operands. -/
theorem raw_values {xs : List Analysis} {ts : List Ty}
    (h : List.Forall₂ (fun (a : Analysis) T => OutcomeIs a.outcome T) xs ts)
    (hh : ((xs.map reading).filterMap Reading.hard).head? = none)
    (hm : ¬ ∃ a ∈ xs.map reading, a.isMissing) :
    List.Forall₂ ValueIs (xs.filterMap raw) ts := by
  induction h with
  | nil => exact .nil
  | @cons a T xs ts ha hr ih =>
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
      | User m => simp [reading, out, why, Reading.hard] at hh

/-- 10.2: the analysis of a strict operator. -/
theorem strict_analysis_spec {U : Universe} {xs : List Analysis} {s : analyses.Strict}
    (op : Operator) (hxs : Stricts U xs s) {ts : List Ty} {T : Ty} (hop : Row op ts T)
    (hn : List.Forall₂ (fun (a : Analysis) T => OutcomeIs a.outcome T) xs ts ∨
      ∃ a ∈ xs.map reading, a.Definitive)
    (hread : readUntil Reading.Definitive (xs.map reading) = xs.map reading) :
    evaluation.strict_analysis s op ⦃ a => Wf U a ∧ OutcomeIs a.outcome T ∧ reading a =
      strict (xs.map reading) (fun vs => (Rules.apply op vs).getD (.veto (.missing ∅))) ⦄ := by
  classical
  unfold evaluation.strict_analysis
  obtain ⟨hraws, h⟩ := hxs
  have hout : evaluation.strict_outcome s.hard s.missing s.keys op
      (alloc.vec.Vec.deref s.values) ⦃ o => WfOutcome U o ∧ OutcomeIs o T ∧ out o =
        strictOut (xs.map reading)
          (fun vs => (Rules.apply op vs).getD (.veto (.missing ∅))) ⦄ := by
    unfold evaluation.strict_outcome strictOut
    have hh := h.hard
    cases hs : s.hard with
    | some r =>
      rw [hs] at hh
      simp only [Option.map_some] at hh
      rw [← hh]
      simp only [spec_ok, out, and_true]
      refine ⟨?_, by simp [OutcomeIs]⟩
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
        refine ⟨?_, by simp [OutcomeIs]⟩
        intro ks hk
        injection hk with hk
        injection hk with hk
        exact hk ▸ h.keysB
      · exact absurd (h.missing.mp hm) hm'
      · exact absurd (h.missing.mpr hm') hm
      · have htyped : List.Forall₂ (fun (a : Analysis) T => OutcomeIs a.outcome T) xs ts := by
          rcases hn with hn | ⟨a, ha, hd⟩
          · exact hn
          · exfalso
            have : a.hard = none := by
              by_contra hx
              obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hx
              have : w ∈ (xs.map reading).filterMap Reading.hard :=
                List.mem_filterMap.mpr ⟨a, ha, hw⟩
              rw [List.head?_eq_none_iff.mp hh.symm] at this
              simp at this
            exact hd.2 this
        have hvals := raw_values htyped hh.symm hm'
        have ha := apply_spec U op (alloc.vec.Vec.deref s.values) (ts := ts) (T := T)
          (by rw [deref_val, hraws]; exact hvals) hop
        step with ha as ⟨o, how, hoT, hoe⟩
        refine ⟨how, hoT, ?_⟩
        rw [deref_val, h.values] at hoe
        rw [hoe]
        rfl
  step with hout as ⟨o, how, hoT, hoe⟩
  have hasked : evaluation.strict_asked s.definitive s.asked ⦃ A => Bounded U A.val ∧
      keys A = if ∃ a ∈ xs.map reading, a.Definitive then ∅
        else union ((xs.map reading).map Reading.askOrOpen) ⦄ := by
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
  step with hana as ⟨a, ha, haw, hao⟩
  refine ⟨haw, hao ▸ hoT, ?_⟩
  rw [ha, hoe, h.openKeys, hAe, strict, hread]

/-- What is known of a term that is a walk. -/
structure WalkTerm (p : Program) (e : Usize) (term : Term) (mode : Mode) (terms : List Usize) :
    Prop where
  at_ : p.terms.val[e.val]? = some term
  walk : walkOf term = some (mode, terms)
  scope : ∀ a ∈ terms, a.val < e.val

theorem conclude_spec (hs : Setting p request) (hok : TableIs p request (allKeys p) t)
    {term : Term} {mode : Mode} {terms : List Usize} (ht : WalkTerm p e term mode terms) {w : Walk}
    (hw : WalkAt mode t.entries.val (terms.map (⟨0#usize, ·⟩)) w)
    (hend : w.reads.val.length = terms.length ∨ w.stopped = true) :
    evaluation.conclude t term (alloc.vec.Vec.deref w.reads) ⦃ a => Wf (allKeys p) a ∧
      WellTyped p e a.outcome ∧
      Ruled request t.entries.val 0#usize (reading a) w.reads.val term ⦄ := by
  unfold evaluation.conclude
  have hin := hw.inRange
  have hin' : InRange (alloc.vec.Vec.deref t.entries).val (alloc.vec.Vec.deref w.reads).val := by
    simpa using hin
  have hwf' : ∀ x ∈ (alloc.vec.Vec.deref t.entries).val, Wf (allKeys p) x.analysis := by
    simpa using hok.wf
  have hend' : w.reads.val.length = (terms.map (⟨0#usize, ·⟩ : Usize → Place)).length ∨
      w.stopped = true := by simpa using hend
  have hread := hw.readUntil
  obtain ⟨places, hplaces, hended⟩ := hw.ended hend'
  have hwalk := ht.walk
  cases term with
  | Primitive op es =>
    simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨rfl, rfl⟩ := hwalk
    have he : e.val < p.terms.val.length := (List.getElem?_eq_some_iff.mp ht.at_).1
    obtain ⟨T, hT⟩ := hs.typed e he
    obtain ⟨-, ts, hts, hrow⟩ := (hasType_primitive ht.at_).mp hT
    have hall := strict_all_spec (allKeys p) (allKeys_card p) (alloc.vec.Vec.deref t.entries)
      (alloc.vec.Vec.deref w.reads) hin' hwf'
    simp only
    step with hall as ⟨s, hst⟩
    rw [deref_val, deref_val] at hst
    have hrs := analysesOf_reading hin
    have hcase : List.Forall₂ (fun (a : Analysis) T => OutcomeIs a.outcome T)
        (analysesOf t.entries.val w.reads.val) ts ∨
        ∃ a ∈ (analysesOf t.entries.val w.reads.val).map reading, a.Definitive := by
      rcases hend with hl | hst'
      · left
        apply hw.typed hok ?_ (by simpa using hl)
        rw [List.forall₂_map_left_iff]
        exact hts
      · right
        rw [hrs]
        exact hw.stopped.mp hst'
    have hsa := strict_analysis_spec op hst hrow hcase (by rw [hrs]; exact hread)
    step with hsa as ⟨a, haw, haT, har⟩
    refine ⟨haw, fun T' hT' => hasType_unique hT hT' ▸ haT, places, hplaces, fun α hα => ?_⟩
    obtain ⟨h1, h2⟩ := hended α hα
    refine ⟨?_, h2.symm⟩
    rw [har, Rules.primitive, strict, strict, hrs]
    simp only [StopsAt] at h1 hread
    rw [h1, hread]
  | Junction β es =>
    simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨rfl, rfl⟩ := hwalk
    have hja := junction_analysis_spec (allKeys p) (allKeys_card p) β
      (alloc.vec.Vec.deref t.entries) (alloc.vec.Vec.deref w.reads) hin' hwf'
      (by rw [deref_val, deref_val]; exact hread)
    simp only
    step with hja as ⟨a, haw, hab, har⟩
    rw [deref_val, deref_val] at har
    refine ⟨haw, fun T' hT' v hv => ?_, places, hplaces, fun α hα => ?_⟩
    · obtain ⟨-, -, rfl⟩ := (hasType_junction ht.at_).mp hT'
      obtain ⟨b, rfl⟩ := hab v hv
      exact .boolean
    · obtain ⟨h1, h2⟩ := hended α hα
      refine ⟨?_, h2.symm⟩
      rw [har, junctionOf, junction, junction]
      simp only [StopsAt] at h1 hread
      rw [h1, hread]
  | _ => simp [walkOf] at hwalk

theorem operands_spec (hs : Setting p request) (hok : TableIs p request (allKeys p) t)
    {term : Term} {mode : Mode} (terms : alloc.vec.Vec Usize)
    (ht : WalkTerm p e term mode terms.val) (w : Walk)
    (hw : WalkAt mode t.entries.val (terms.val.map (⟨0#usize, ·⟩)) w) :
    evaluation.operands t term mode 0#usize (alloc.vec.Vec.deref terms) w ⦃ r =>
      StepOk p request t e term r ⦄ := by
  unfold evaluation.operands
  have he : e.val < p.terms.val.length := (List.getElem?_eq_some_iff.mp ht.at_).1
  have hro := walk_operands_spec hok (alloc.vec.Vec.deref terms) w
    (ps := terms.val.map (⟨0#usize, ·⟩)) (by simp) (by
      intro a ha
      rw [deref_val] at ha
      have := ht.scope a ha
      omega) hw
  step with hro as ⟨r, hwk⟩
  obtain ⟨hr, hn⟩ := hwk
  cases hneed : r.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨hm, hsl⟩ := hn
    rw [List.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    simp only [spec_ok]
    exact ⟨rfl, ht.scope a ha, hsl, mode, terms.val, ht.walk, hr⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    have hc := conclude_spec hs hok ht hr (by simpa using hn)
    step with hc as ⟨a, h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩

theorem choose_spec (hs : Setting p request) (hok : TableIs p request (allKeys p) t)
    {d : Usize} {bs : alloc.vec.Vec Branch}
    (ht : p.terms.val[e.val]? = some (.Choose d bs)) (c : Choosing) {T : Ty}
    (hT : HasType p e T)
    (h : ChoiceAt (allKeys p) T t.entries.val (branchPlaces bs.val) ⟨0#usize, d⟩ c)
    (hopen : c.«end» = none) :
    evaluation.choose t 0#usize d (alloc.vec.Vec.deref bs) c ⦃ r =>
      StepOk p request t e (.Choose d bs) r ⦄ := by
  unfold evaluation.choose
  have he : e.val < p.terms.val.length := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨hscope, -, hdT, hbT⟩ := (hasType_choose ht).mp hT
  have hd : d.val < e.val := hscope d (by simp [parts])
  have hb : ∀ b ∈ bs.val, b.condition.val < e.val ∧ b.body.val < e.val := by
    intro b hb
    constructor
    · apply hscope
      simp only [parts, List.mem_append, List.mem_flatMap, List.mem_cons]
      exact .inl ⟨b, hb, .inl rfl⟩
    · apply hscope
      simp only [parts, List.mem_append, List.mem_flatMap, List.mem_cons]
      exact .inl ⟨b, hb, .inr (.inl rfl)⟩
  have hplaces : ∀ b ∈ branchPlaces bs.val, (b.1.frame = 0#usize ∧ b.1.term.val < e.val) ∧
      (b.2.frame = 0#usize ∧ b.2.term.val < e.val) := by
    intro b hbm
    simp only [branchPlaces, List.mem_reverse, List.mem_map] at hbm
    obtain ⟨b', hb', rfl⟩ := hbm
    exact ⟨⟨rfl, (hb b' hb').1⟩, rfl, (hb b' hb').2⟩
  have hbodies : ∀ b ∈ branchPlaces bs.val, HasType p b.2.term T := by
    intro b hbm
    simp only [branchPlaces, List.mem_reverse, List.mem_map] at hbm
    obtain ⟨b', hb', rfl⟩ := hbm
    exact hbT b' hb'
  have hat : AtBranches p request (allKeys p) T t
      (branchPlaces (alloc.vec.Vec.deref bs).val) ⟨0#usize, d⟩ c := by
    rw [deref_val]
    refine ⟨hok, h, hopen, ?_, ?_, ⟨rfl, by simp only; omega⟩, hbodies, hdT⟩
    · rw [branchPlaces_length]
      exact hs.size.widths _ (List.mem_of_getElem? ht)
    · intro b hbm
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hplaces b hbm
      exact ⟨⟨h1, by omega⟩, h3, by omega⟩
  have hrb := read_branches_spec _ _ hat
  step with hrb as ⟨s, hscan⟩
  rw [deref_val] at hscan
  obtain ⟨hc, hn⟩ := hscan
  cases hneed : s.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨h1, h2, h3⟩ := hn
    simp only [spec_ok]
    have hpl : pl.frame = 0#usize ∧ pl.term.val < e.val := by
      rcases h3 with rfl | ⟨b, hbm, rfl | rfl⟩
      · exact ⟨rfl, hd⟩
      · exact (hplaces b hbm).1
      · exact (hplaces b hbm).2
    exact ⟨hpl.1, hpl.2, h2, d, bs, T, rfl, hT, h1, hc⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    cases hend : s.choosing.«end» with
    | none => exact absurd hend hn
    | some a =>
      simp only
      have hf := fold_branches_spec (allKeys_card p) hok (alloc.vec.Vec.deref s.choosing.unsettled)
        a (hc.wf a hend) (hc.typed a hend) (by rw [deref_val]; exact hc.scope)
        (by rw [deref_val]; exact hc.bodies)
      step with hf as ⟨r, hr, hrT, hre⟩
      obtain ⟨places, hrd, hpl⟩ := hc.reads
      refine ⟨hr, fun T' hT' => hasType_unique hT hT' ▸ hrT, places, hrd, fun α hα => ?_⟩
      simp only [Rule]
      have hv := hc.value α hα
      have hp := hpl α hα
      rw [hend] at hv hp
      refine ⟨?_, ?_⟩
      · rw [hre, deref_val, ← hv]; rfl
      · rw [List.append_nil] at hp
        exact hp.symm

theorem parameter_spec (hs : Setting p request) {x : Usize} {d : Parameter}
    (hd : p.parameters.val[x.val]? = some d) :
    evaluation.parameter request 0#usize x ⦃ a => Wf (allKeys p) a ∧
      OutcomeIs a.outcome d.declared ∧
      reading a = Rules.parameter request ⟨0#usize, x⟩ ⦄ := by
  unfold evaluation.parameter
  have hl := hs.accepted.length
  have hx := (List.getElem?_eq_some_iff.mp hd).1
  step as ⟨o, ho⟩
  have ho' : request.values.val[x.val]? = some o := by
    rw [List.getElem?_eq_getElem (by omega), ho]
  cases o with
  | none =>
    have hu := unprovided_spec (allKeys p) ⟨0#usize, x⟩ (mem_allKeys hx)
    simp only
    step with hu as ⟨a, ha, haw, w, hao⟩
    refine ⟨haw, ?_, ?_⟩
    · intro v hv; rw [hao] at hv; simp at hv
    · rw [ha, Rules.parameter, ho']
  | some g =>
    have hshape := hs.accepted.shape _ _ _ hd ho'
    simp only
    have hg : evaluation.given g ⦃ v => ValueIs v d.declared ∧ val v = Rules.given g ⦄ := by
      unfold evaluation.given
      generalize d.declared = dT at hshape
      cases hshape with
      | boolean => simp [val, Rules.given, ValueIs.boolean]
      | number hr =>
        simp only
        step as ⟨r', hr'⟩
        rw [hr']
        exact ⟨.number hr, rfl⟩
      | ratio hr =>
        simp only
        step as ⟨r', hr'⟩
        rw [hr']
        exact ⟨.ratio hr, rfl⟩
    step with hg as ⟨v, hv, hvg⟩
    have hu := settled_spec (allKeys p) v
    step with hu as ⟨a, ha, haw, hao⟩
    refine ⟨haw, ?_, ?_⟩
    · intro v' hv'
      rw [hao] at hv'
      injection hv' with hv'
      exact hv' ▸ hv
    · rw [ha, Rules.parameter, ho', hvg]

theorem alone_spec {a : Analysis} {term : Term} (hw : Wf (allKeys p) a)
    (hT : WellTyped p e a.outcome)
    (hr : ∀ α, Rule request α 0#usize (reading a) [] term) :
    evaluation.alone a ⦃ r => StepOk p request t e term r ⦄ := by
  unfold evaluation.alone
  simp only [spec_ok]
  refine ⟨hw, hT, [], by simpa using Reads.nil _, fun α _ => hr α⟩

theorem literal_spec {term : Term} (v : Value) (hv : ∀ T, HasType p e T → ValueIs v T)
    (hr : ∀ α, Rule request α 0#usize (settledValue (val v)) [] term) :
    (do let a ← analyses.settled v
        evaluation.alone a) ⦃ r => StepOk p request t e term r ⦄ := by
  have hu := settled_spec (allKeys p) v
  step with hu as ⟨a, ha, haw, hao⟩
  refine alone_spec haw (fun T hT v' hv' => ?_) (fun α => ha ▸ hr α)
  rw [hao] at hv'
  injection hv' with hv'
  exact hv' ▸ hv T hT

theorem probing_spec (hok : TableIs p request (allKeys p) t) {a : Usize}
    (ht : p.terms.val[e.val]? = some (.Probe a)) (hlt : a.val < e.val) :
    evaluation.probing t ⟨0#usize, a⟩ ⦃ r => StepOk p request t e (.Probe a) r ⦄ := by
  unfold evaluation.probing
  have he : e.val < p.terms.val.length := (List.getElem?_eq_some_iff.mp ht).1
  have hfind := find_spec hok ⟨0#usize, a⟩ rfl (by simp only; omega)
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨rfl, hlt, ho, trivial⟩
  | some u =>
    obtain ⟨x, hx, hxp⟩ := ho
    simp only
    have hix := index_entry hx
    step with hix as ⟨x', hx'⟩
    subst hx'
    have hwf := hok.wf x' (List.mem_of_getElem? hx)
    have hp := probe_spec (allKeys p) x'.analysis hwf
    step with hp as ⟨r, hrw, hrb, hrr⟩
    have : (alloc.vec.Vec.new Read).length < Usize.max := by simp; scalar_tac
    step as ⟨rs, hrs⟩
    refine ⟨hrw, fun T hT v hv => ?_, [(x'.place, true)], ?_, fun α hα => ?_⟩
    · obtain ⟨-, -, rfl⟩ := (hasType_probe ht).mp hT
      obtain ⟨b, rfl⟩ := hrb v hv
      exact .boolean
    · have := (Reads.nil t.entries.val).push hx true
      simpa [hrs] using this
    · refine ⟨?_, by rw [hxp]⟩
      rw [hrr, ← hxp, hα x' (List.mem_of_getElem? hx)]

theorem step_spec (hs : Setting p request) (hok : TableIs p request (allKeys p) t)
    {term : Term} (ht : p.terms.val[e.val]? = some term) (s : State)
    (h : StateOk t.entries.val p e term s) :
    evaluation.step request t term 0#usize s ⦃ r => StepOk p request t e term r ⦄ := by
  unfold evaluation.step
  have he : e.val < p.terms.val.length := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨T, hT⟩ := hs.typed e he
  have hwalk : ∀ mode terms, walkOf term = some (mode, terms) →
      evaluation.walk_of s ⦃ w => WalkAt mode t.entries.val (terms.map (⟨0#usize, ·⟩)) w ⦄ := by
    intro mode terms hw
    unfold evaluation.walk_of
    cases s with
    | Start => exact no_operands_spec mode _ _
    | Walk w =>
      obtain ⟨mode', terms', hw', hat⟩ := h
      rw [hw] at hw'
      simp only [Option.some.injEq, Prod.mk.injEq] at hw'
      obtain ⟨rfl, rfl⟩ := hw'
      simpa using hat
    | Choice c =>
      obtain ⟨d, bs, T', rfl, -⟩ := h
      simp [walkOf] at hw
  cases term with
  | Boolean b =>
    simp only
    refine literal_spec (.Boolean b) (fun T hT => ?_) (fun α => ⟨rfl, rfl⟩)
    rw [(hasType_boolean ht).mp hT]; exact .boolean
  | Number q =>
    simp only
    step as ⟨q', hq'⟩
    subst hq'
    refine literal_spec (.Number q') (fun T hT => ?_) (fun α => ⟨rfl, rfl⟩)
    obtain ⟨h1, rfl⟩ := (hasType_number ht).mp hT
    exact .number h1
  | Ratio q =>
    simp only
    step as ⟨q', hq'⟩
    subst hq'
    refine literal_spec (.Ratio q') (fun T hT => ?_) (fun α => ⟨rfl, rfl⟩)
    obtain ⟨h1, rfl⟩ := (hasType_ratio ht).mp hT
    exact .ratio h1
  | Parameter x =>
    simp only
    obtain ⟨d, hd, rfl⟩ := (hasType_parameter ht).mp hT
    have hu := parameter_spec hs hd
    step with hu as ⟨a, haw, haT, ha⟩
    exact alone_spec haw (fun T' hT' => hasType_unique hT hT' ▸ haT) fun α => ⟨ha, rfl⟩
  | Primitive op terms =>
    simp only
    have hw := hwalk .Strict terms.val rfl
    step with hw as ⟨w, hwa⟩
    exact operands_spec hs hok terms ⟨ht, rfl, ((hasType_primitive ht).mp hT).1⟩ w hwa
  | Junction β terms =>
    simp only
    have hw := hwalk (.Junction β) terms.val rfl
    step with hw as ⟨w, hwa⟩
    exact operands_spec hs hok terms ⟨ht, rfl, ((hasType_junction ht).mp hT).1⟩ w hwa
  | Choose d bs =>
    simp only
    have hc : evaluation.choice_of s ⦃ c => c.«end» = none ∧ ChoiceAt (allKeys p) T t.entries.val
        (branchPlaces bs.val) ⟨0#usize, d⟩ c ⦄ := by
      unfold evaluation.choice_of
      cases s with
      | Start =>
        simp only
        have hu := no_branches_spec (allKeys p) T t.entries.val (branchPlaces bs.val) ⟨0#usize, d⟩
        step with hu as ⟨c, hc, hce⟩
        exact ⟨hce, hc⟩
      | Walk w =>
        obtain ⟨mode, terms, hw, -⟩ := h
        simp [walkOf] at hw
      | Choice c =>
        obtain ⟨d', bs', T', heq, hT', hce, hc⟩ := h
        injection heq with h1 h2
        subst h1 h2
        rw [hasType_unique hT hT']
        simpa using ⟨hce, hc⟩
    step with hc as ⟨c, hce, hca⟩
    exact choose_spec hs hok ht c hT hca hce
  | Veto k m T' =>
    simp only
    have hv : evaluation.veto k m ⦃ a => Wf (allKeys p) a ∧ (∃ w, a.outcome = .Veto w) ∧
        reading a = Rules.veto k m ⦄ := by
      unfold evaluation.veto
      cases k with
      | User =>
        simp only
        have hu := fixed_spec (allKeys p) (.User m) (by intro ks hk; simp at hk)
        step with hu as ⟨a, ha, haw, hao⟩
        exact ⟨haw, ⟨_, hao⟩, ha⟩
      | Computation =>
        simp only
        have hu := fixed_spec (allKeys p) (.Computation (.Program m)) (by intro ks hk; simp at hk)
        step with hu as ⟨a, ha, haw, hao⟩
        exact ⟨haw, ⟨_, hao⟩, ha⟩
    step with hv as ⟨a, haw, w, haw', ha⟩
    refine alone_spec haw (fun T hT v hv => ?_) fun α => ⟨ha, rfl⟩
    rw [haw'] at hv
    simp at hv
  | Probe a =>
    simp only
    exact probing_spec hok ht ((hasType_probe ht).mp hT).1

/-! ## The machine -/

/-- A task that is begun and not ended. -/
structure TaskOk (p : Program) (t : Table) (k : Task) : Prop where
  frame : k.place.frame = 0#usize
  absent : t.slots.val[k.place.term.val]? = some none
  state : ∃ term, p.terms.val[k.place.term.val]? = some term ∧
    StateOk t.entries.val p k.place.term term k.state

/-- The tasks of a running machine: each is of a term before the one it was begun by. -/
structure TasksOk (p : Program) (t : Table) (root : Place) (ks : List Task) : Prop where
  each : ∀ k ∈ ks, TaskOk p t k
  descending : ks.Pairwise (fun a b => b.place.term.val < a.place.term.val)
  root : ks.head?.map (·.place) = some root

/-- The places with entries and the places being evaluated are different terms. -/
theorem room {p : Program} {request : Request} {t : Table} {ks : List Task}
    (hok : TableIs p request (allKeys p) t) (heach : ∀ k ∈ ks, TaskOk p t k)
    (hdesc : ks.Pairwise (fun a b => b.place.term.val < a.place.term.val)) :
    t.entries.val.length + ks.length ≤ p.terms.val.length := by
  have hnd : (t.entries.val.map (·.place.term.val) ++ ks.map (·.place.term.val)).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_iff_injective_get]
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [List.length_map] at hi hj
      simp only [List.get_eq_getElem, List.getElem_map] at hij
      have hp : (t.entries.val[i]).place = (t.entries.val[j]).place := by
        have h1 := hok.frame _ (List.getElem_mem hi)
        have h2 := hok.frame _ (List.getElem_mem hj)
        revert h1 h2 hij
        generalize (t.entries.val[i]).place = a
        generalize (t.entries.val[j]).place = b
        obtain ⟨f, n⟩ := a
        obtain ⟨f', n'⟩ := b
        simp only
        rintro hn rfl rfl
        rw [show n = n' by scalar_tac]
      simpa using hok.unique (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hp
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact hdesc.imp (fun hab => by omega)
    · rintro a ha b hb rfl
      rw [List.mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨k, hk, hkx⟩ := hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨u, -, hu⟩ := hok.slot i _ (List.getElem?_eq_getElem hi)
      have := (heach k hk).absent
      rw [hkx, hu] at this
      simp at this
  have hsub : (t.entries.val.map (·.place.term.val) ++ ks.map (·.place.term.val)) ⊆
      List.range p.terms.val.length := by
    intro a ha
    rw [List.mem_range]
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact hok.scope x hx
    · rw [List.mem_map] at ha
      obtain ⟨k, hk, rfl⟩ := ha
      obtain ⟨term, ht, -⟩ := (heach k hk).state
      exact (List.getElem?_eq_some_iff.mp ht).1
  have := (hnd.subperm hsub).length_le
  simpa using this

/-- The machine, with its tasks. -/
def tasks (m : Machine) : List Task := m.suspended.val.take m.depth.val ++ [m.current]

structure MachineOk (p : Program) (request : Request) (root : Place) (m : Machine) : Prop where
  table : TableIs p request (allKeys p) m.table
  depth : m.depth.val ≤ m.suspended.val.length
  running : m.running = true → TasksOk p m.table root (tasks m)
  done : m.running = false → (m.table.entries.val.getLast?).map (·.place) = some root

@[step]
theorem start_spec (pl : Place) : evaluation.start pl ⦃ k => k.place = pl ∧ k.state = .Start ⦄ := by
  unfold evaluation.start
  simp

theorem suspend_spec (sus : alloc.vec.Vec Task) (depth : Usize) (k : Task)
    (h : depth.val ≤ sus.val.length) (hroom : depth.val < Usize.max) :
    evaluation.suspend sus depth k ⦃ r => r.val.take (depth.val + 1) =
      sus.val.take depth.val ++ [k] ∧ depth.val + 1 ≤ r.val.length ⦄ := by
  unfold evaluation.suspend
  simp only
  split_ifs with hc
  · have hc' : depth.val < sus.val.length := by scalar_tac
    step as ⟨_, back, h1, h2⟩
    simp only [h2, alloc.vec.Vec.set_val_eq, List.length_set]
    refine ⟨?_, by omega⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hc')]
    simp [List.take_set_of_le]
  · have hc' : depth.val = sus.val.length := by scalar_tac
    have : sus.length < Usize.max := by scalar_tac
    step as ⟨r, hr⟩
    rw [hr, hc']
    simp

/-- An entry more. -/
theorem TableOk.push {U : Universe} {es : List Entry} {sl : List (Option Usize)}
    (hok : TableOk p request U es sl) {pl : Place} (hf : pl.frame = 0#usize)
    (ha : sl[pl.term.val]? = some none) {term : Term}
    (ht : p.terms.val[pl.term.val]? = some term) {c : Conclusion} (hw : Wf U c.analysis)
    (hT : WellTyped p pl.term c.analysis.outcome)
    (hr : Ruled request es 0#usize (reading c.analysis) c.reads.val term) {u : Usize}
    (hu : u.val = es.length) :
    TableOk p request U (es ++ [⟨pl, c.analysis, c.reads⟩]) (sl.set pl.term.val (some u)) where
  length := by rw [List.length_set]; exact hok.length
  frame e he := by
    rcases List.mem_append.mp he with he | he
    · exact hok.frame e he
    · rw [List.mem_singleton.mp he]; exact hf
  scope e he := by
    rcases List.mem_append.mp he with he | he
    · exact hok.scope e he
    · rw [List.mem_singleton.mp he]; exact (List.getElem?_eq_some_iff.mp ht).1
  slot i e hi := by
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [List.getElem?_append_left hl] at hi
      obtain ⟨v, hv, hs⟩ := hok.slot i e hi
      refine ⟨v, hv, ?_⟩
      rw [List.getElem?_set_ne, hs]
      intro heq
      rw [heq, hs] at ha
      simp at ha
    · rw [List.getElem?_append_right hl] at hi
      have h0 : i - es.length = 0 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp; omega)] at hi
        simp at hi
      rw [h0] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      refine ⟨u, by omega, ?_⟩
      rw [List.getElem?_set_self]
      exact (List.getElem?_eq_some_iff.mp ha).1
  entry n v hv := by
    by_cases hn : n = pl.term.val
    · subst hn
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp ha).1] at hv
      simp only [Option.some.injEq] at hv
      subst hv
      exact ⟨_, by rw [hu, List.getElem?_concat_length], rfl⟩
    · rw [List.getElem?_set_ne (fun h => hn h.symm)] at hv
      obtain ⟨e, he, hp⟩ := hok.entry n v hv
      refine ⟨e, ?_, hp⟩
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1, he]
  wf e he := by
    rcases List.mem_append.mp he with he | he
    · exact hok.wf e he
    · rw [List.mem_singleton.mp he]; exact hw
  typed e he := by
    rcases List.mem_append.mp he with he | he
    · exact hok.typed e he
    · rw [List.mem_singleton.mp he]; exact hT
  before i e hi r hr' := by
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [List.getElem?_append_left hl] at hi
      exact hok.before i e hi r hr'
    · rw [List.getElem?_append_right hl] at hi
      have hm := List.mem_of_getElem? hi
      rw [List.mem_singleton] at hm
      subst hm
      obtain ⟨places, hrd, -⟩ := hr
      exact lt_of_lt_of_le (hrd.scope r hr') hl
  ruled e he := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨t', h1, h2⟩ := hok.ruled e he
      exact ⟨t', h1, h2.extend _⟩
    · rw [List.mem_singleton.mp he]
      refine ⟨term, ht, ?_⟩
      simp only [hf]
      exact hr.extend _

theorem end_spec (hs : Setting p request) (hok : TableIs p request (allKeys p) t) {pl : Place}
    (hf : pl.frame = 0#usize) (ha : t.slots.val[pl.term.val]? = some none) {term : Term}
    (ht : p.terms.val[pl.term.val]? = some term) {c : Conclusion}
    (hw : Wf (allKeys p) c.analysis) (hT : WellTyped p pl.term c.analysis.outcome)
    (hr : Ruled request t.entries.val 0#usize (reading c.analysis) c.reads.val term)
    (hlt : t.entries.val.length < p.terms.val.length) :
    evaluation.end t pl c ⦃ r => TableIs p request (allKeys p) r ∧
      r.entries.val = t.entries.val ++ [⟨pl, c.analysis, c.reads⟩] ∧
      ∀ n, n ≠ pl.term.val → r.slots.val[n]? = t.slots.val[n]? ⦄ := by
  unfold evaluation.end
  have hsz := hs.size.terms
  have hpt : pl.term.val < t.slots.val.length := (List.getElem?_eq_some_iff.mp ha).1
  step as ⟨_, back, h1, h2⟩
  have : t.entries.length < Usize.max := by scalar_tac
  step as ⟨v, hv⟩
  have hpush := hok.push hf ha ht hw hT hr (u := alloc.vec.Vec.len t.entries) (by simp)
  refine ⟨?_, hv, fun n hn => ?_⟩
  · unfold TableIs
    simp only [hv, h2, alloc.vec.Vec.set_val_eq]
    exact hpush
  · simp only [h2, alloc.vec.Vec.set_val_eq]
    rw [List.getElem?_set_ne (fun h => hn h.symm)]

theorem TaskOk.extend {t' : Table} {k : Task} {e : Entry} (h : TaskOk p t k)
    (he : t'.entries.val = t.entries.val ++ [e])
    (hsl : t'.slots.val[k.place.term.val]? = t.slots.val[k.place.term.val]?) : TaskOk p t' k where
  frame := h.frame
  absent := by rw [hsl]; exact h.absent
  state := by
    obtain ⟨term, ht, hst⟩ := h.state
    exact ⟨term, ht, by rw [he]; exact hst.extend e⟩

/-- How much the machine still has to do. -/
def work (p : Program) (m : Machine) : Nat :=
  2 * (p.terms.val.length - m.table.entries.val.length) - m.depth.val

variable {root : Place} {m : Machine}

theorem descend_spec (hs : Setting p request) (hm : MachineOk p request root m)
    (hrun : m.running = true) (bound : Usize) (hb : bound.val = p.terms.val.length)
    (k : Task) (pl : Place) (hk : k.place = m.current.place) (hpf : pl.frame = 0#usize)
    (hpl : pl.term.val < m.current.place.term.val)
    (hab : m.table.slots.val[pl.term.val]? = some none)
    (hst : ∃ term, p.terms.val[k.place.term.val]? = some term ∧
      StateOk m.table.entries.val p k.place.term term k.state) (c' : Task) :
    evaluation.descend bound { m with current := c' } k pl ⦃ r => MachineOk p request root r ∧
      work p r < work p m ∧ m.table.entries.val <+: r.table.entries.val ⦄ := by
  have hsz := hs.size.terms
  have hts := hm.running hrun
  have hd := hm.depth
  have hlen : (tasks m).length = m.depth.val + 1 := by
    simp only [tasks, List.length_append, List.length_singleton, List.length_take]; omega
  have hcur : m.current ∈ tasks m := by simp [tasks]
  have hcok := hts.each _ hcur
  have hpt : pl.term.val < p.terms.val.length := by
    have := (List.getElem?_eq_some_iff.mp hab).1
    rw [hm.table.length] at this
    exact this
  -- the task that is suspended
  have hkok : TaskOk p m.table k :=
    ⟨by rw [hk]; exact hcok.frame, by rw [hk]; exact hcok.absent, hst⟩
  have hnew : ∀ k' : Task, k'.place = pl → k'.state = .Start → TaskOk p m.table k' := by
    intro k' h1 h2
    refine ⟨by rw [h1]; exact hpf, by rw [h1]; exact hab, p.terms.val[pl.term.val], ?_, ?_⟩
    · rw [h1]; exact List.getElem?_eq_getElem hpt
    · rw [h2]; trivial
  have hks : ∀ k' : Task, k'.place = pl → k'.state = .Start →
      TasksOk p m.table root (m.suspended.val.take m.depth.val ++ [k] ++ [k']) := by
    intro k' h1 h2
    have hdesc := hts.descending
    simp only [tasks] at hdesc
    rw [List.pairwise_append] at hdesc
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | rfl
      · exact hts.each x (by simp [tasks, hx])
      · exact hkok
      · exact hnew _ h1 h2
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hdesc.1, by simp, ?_⟩, by simp, ?_⟩
      · intro x hx y hy
        rw [List.mem_singleton] at hy
        subst hy
        rw [hk]
        exact hdesc.2.2 x hx _ (by simp)
      · intro x hx y hy
        rw [List.mem_singleton] at hy
        subst hy
        rw [h1]
        rcases List.mem_append.mp hx with hx | hx
        · have := hdesc.2.2 x hx m.current (by simp)
          omega
        · rw [List.mem_singleton.mp hx, hk]; exact hpl
    · have hr := hts.root
      simp only [tasks] at hr
      cases hl : m.suspended.val.take m.depth.val with
      | nil => rw [hl] at hr; simpa [hk] using hr
      | cons a l => rw [hl] at hr; simpa using hr
  have hks0 := hks (⟨pl, .Start⟩ : evaluation.Task) rfl rfl
  have hr2 := room (t := m.table) hm.table hks0.each hks0.descending
  have hl2 : (m.suspended.val.take m.depth.val ++ [k] ++ [(⟨pl, .Start⟩ : evaluation.Task)]).length =
      m.depth.val + 2 := by
    simp only [List.length_append, List.length_singleton, List.length_take]; omega
  rw [hl2] at hr2
  unfold evaluation.descend
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step
  have hsus := suspend_spec m.suspended m.depth k hd (by scalar_tac)
  step with hsus as ⟨v, hv, hvl⟩
  step as ⟨i3, hi3⟩
  step as ⟨k', hk1, hk2⟩
  refine ⟨⟨hm.table, by simp only [hi3]; exact hvl, fun _ => ?_, by simp⟩, ?_⟩
  · simp only [tasks, hi3, hv]
    exact hks k' hk1 hk2
  · refine ⟨?_, List.prefix_refl _⟩
    simp only [work, hi3]
    omega

theorem ascend_spec (hs : Setting p request) (hm : MachineOk p request root m)
    (hrun : m.running = true) {term : Term}
    (ht : p.terms.val[m.current.place.term.val]? = some term) {c : Conclusion}
    (hw : Wf (allKeys p) c.analysis)
    (hT : WellTyped p m.current.place.term c.analysis.outcome)
    (hr : Ruled request m.table.entries.val 0#usize (reading c.analysis) c.reads.val term)
    (c' : Task) :
    evaluation.ascend { m with current := c' } m.current.place c ⦃ r =>
      MachineOk p request root r ∧ work p r < work p m ∧
        m.table.entries.val <+: r.table.entries.val ⦄ := by
  have hsz := hs.size.terms
  have hts := hm.running hrun
  have hd := hm.depth
  have hlen : (tasks m).length = m.depth.val + 1 := by
    simp only [tasks, List.length_append, List.length_singleton, List.length_take]; omega
  have hcur : m.current ∈ tasks m := by simp [tasks]
  have hcok := hts.each _ hcur
  have hroom := room hm.table hts.each hts.descending
  rw [hlen] at hroom
  have hdesc := hts.descending
  simp only [tasks] at hdesc
  rw [List.pairwise_append] at hdesc
  unfold evaluation.ascend
  have hend := end_spec hs hm.table hcok.frame hcok.absent ht hw hT hr (by omega)
  step with hend as ⟨t', ht', hes, hsl⟩
  have hentries : t'.entries.val.length = m.table.entries.val.length + 1 := by rw [hes]; simp
  split_ifs with hd0
  · simp only [spec_ok]
    have hd0' : m.depth.val = 0 := by scalar_tac
    refine ⟨⟨ht', hd, by simp, fun _ => ?_⟩, ?_⟩
    · have hroot := hts.root
      simp only [tasks, hd0', List.take_zero, List.nil_append] at hroot
      simp only [hes, List.getLast?_concat]
      simpa using hroot
    · refine ⟨?_, by simp only [hes]; exact List.prefix_append _ _⟩
      simp only [work, hentries]
      omega
  · have hd1 : 0 < m.depth.val := by scalar_tac
    step as ⟨i, hi⟩
    have hi' : i.val < m.suspended.val.length := by omega
    step as ⟨k, back, h1, h2⟩
    step as ⟨k2, hk2⟩
    have hsplit : m.suspended.val.take m.depth.val =
        m.suspended.val.take i.val ++ [m.suspended.val[i.val]] := by
      rw [show m.depth.val = i.val + 1 by omega, List.take_succ_eq_append_getElem hi']
    refine ⟨⟨ht', ?_, fun _ => ?_, ?_⟩, ?_⟩
    · simp only [h2, alloc.vec.Vec.set_val_eq, List.length_set]; omega
    · have hks : tasks ⟨t', back k2, i, k, m.running⟩ = m.suspended.val.take m.depth.val := by
        simp only [tasks, h2, alloc.vec.Vec.set_val_eq, hsplit, h1]
        rw [List.take_set_of_le (le_refl _)]
      rw [hks]
      refine ⟨fun x hx => ?_, hdesc.1, ?_⟩
      · refine (hts.each x (by simp [tasks, hx])).extend hes ?_
        apply hsl
        have := hdesc.2.2 x hx m.current (by simp)
        omega
      · have hroot := hts.root
        simp only [tasks] at hroot
        rw [hsplit] at hroot ⊢
        cases hl : m.suspended.val.take i.val with
        | nil => rw [hl] at hroot; simpa using hroot
        | cons a l => rw [hl] at hroot; simpa using hroot
    · simp [hrun]
    · refine ⟨?_, by simp only [hes]; exact List.prefix_append _ _⟩
      simp only [work, hentries]
      omega

/-- The plan is of an accepted program and the request. -/
structure Planned (plan : Plan) (request : Request) : Prop where
  setting : Setting plan.program request
  bound : plan.bound.val = plan.program.terms.val.length

variable {plan : Plan}

theorem advance_spec (hp : Planned plan request) (hm : MachineOk plan.program request root m)
    (hrun : m.running = true) :
    evaluation.advance plan request m ⦃ r => MachineOk plan.program request root r ∧
      work plan.program r < work plan.program m ∧
        m.table.entries.val <+: r.table.entries.val ⦄ := by
  have hts := hm.running hrun
  have hcur : m.current ∈ tasks m := by simp [tasks]
  have hcok := hts.each _ hcur
  obtain ⟨term, ht, hst⟩ := hcok.state
  have hlt := (List.getElem?_eq_some_iff.mp ht).1
  unfold evaluation.advance
  step as ⟨term', hterm⟩
  have hte : term' = term := by
    rw [List.getElem?_eq_getElem hlt] at ht
    rw [hterm]; exact Option.some.inj ht
  subst hte
  step as ⟨idle, hidle⟩
  rw [hcok.frame]
  have hst' := step_spec hp.setting hm.table ht m.current.state hst
  step with hst' as ⟨next, hnext⟩
  cases next with
  | Need pl s =>
    obtain ⟨h1, h2, h3, h4⟩ := hnext
    exact descend_spec hp.setting hm hrun plan.bound hp.bound ⟨m.current.place, s⟩ pl rfl h1 h2
      h3 ⟨term', ht, h4⟩ idle
  | Done c =>
    obtain ⟨h1, h2, h3⟩ := hnext
    exact ascend_spec hp.setting hm hrun ht h1 h2 h3 idle

/-- Evaluating a place that has no entry gives it the last one. -/
theorem run_spec (hp : Planned plan request)
    (hok : TableIs plan.program request (allKeys plan.program) t) (pl : Place)
    (hf : pl.frame = 0#usize) (hab : t.slots.val[pl.term.val]? = some none) :
    evaluation.run plan request t pl ⦃ r =>
      TableIs plan.program request (allKeys plan.program) r ∧
        (r.entries.val.getLast?).map (·.place) = some pl ∧
        t.entries.val <+: r.entries.val ⦄ := by
  unfold evaluation.run
  step as ⟨k, hk1, hk2⟩
  unfold evaluation.run_loop
  apply loop.spec_decr_nat (measure := fun (m : Machine) => work plan.program m)
    (inv := fun m => MachineOk plan.program request pl m ∧
      t.entries.val <+: m.table.entries.val)
  · rintro m ⟨hm, hpre⟩
    unfold evaluation.run_loop.body
    split_ifs with hrun
    · have ha := advance_spec hp hm hrun
      step with ha as ⟨m', hm', hw, hpre'⟩
      exact ⟨hm', hpre.trans hpre', hw⟩
    · simp only [spec_ok]
      exact ⟨hm.table, hm.done (by simpa using hrun), hpre⟩
  · have hpt : pl.term.val < plan.program.terms.val.length := by
      have := (List.getElem?_eq_some_iff.mp hab).1
      rw [hok.length] at this
      exact this
    refine ⟨⟨hok, by simp, fun _ => ⟨?_, by simp [tasks], by simp [tasks, hk1]⟩, by simp⟩,
      List.prefix_refl _⟩
    intro x hx
    simp only [tasks, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · simp at hx
    · exact ⟨by rw [hk1]; exact hf, by rw [hk1]; exact hab, _,
        by rw [hk1]; exact List.getElem?_eq_getElem hpt, by rw [hk2]; trivial⟩

theorem evaluate_spec (hp : Planned plan request)
    (hok : TableIs plan.program request (allKeys plan.program) t) (pl : Place)
    (hf : pl.frame = 0#usize) (hlt : pl.term.val < plan.program.terms.val.length) :
    evaluation.evaluate plan request t pl ⦃ r =>
      TableIs plan.program request (allKeys plan.program) r.table ∧
        (∃ e, r.table.entries.val[r.entry.val]? = some e ∧ e.place = pl) ∧
        t.entries.val <+: r.table.entries.val ⦄ := by
  unfold evaluation.evaluate
  have hfind := find_spec hok pl hf hlt
  step with hfind as ⟨o, ho⟩
  cases o with
  | some u =>
    simp only [spec_ok]
    exact ⟨hok, ho, List.prefix_refl _⟩
  | none =>
    simp only
    have hr := run_spec hp hok pl hf ho
    step with hr as ⟨t', ht', hl, hpre⟩
    have hne : t'.entries.val ≠ [] := by
      intro h; rw [h] at hl; simp at hl
    have hlen : 0 < t'.entries.val.length := List.length_pos_iff.mpr hne
    step as ⟨i, hi⟩
    refine ⟨ht', ?_, hpre⟩
    rw [List.getLast?_eq_getElem?] at hl
    rw [show i.val = t'.entries.val.length - 1 by scalar_tac]
    obtain ⟨e, he, hep⟩ := Option.map_eq_some_iff.mp hl
    exact ⟨e, he, hep⟩

@[step]
theorem with_outlet_spec (os : alloc.vec.Vec Usize) (u : Usize) (h : os.length < Usize.max) :
    evaluation.with_outlet os u ⦃ r => r.val = os.val ++ [u] ⦄ := by
  unfold evaluation.with_outlet
  step*

/-- The answer after some of the results. -/
structure AnsweringOk (p : Program) (request : Request) (n : Nat) (a : Answering) : Prop where
  table : TableIs p request (allKeys p) a.table
  length : a.outlets.val.length = n
  outlets : ∀ (i : Nat) (o : Outlet), i < n → p.outlets.val[i]? = some o →
    ∃ u : Usize, a.outlets.val[i]? = some u ∧
      (a.table.entries.val[u.val]?).map (·.place) = some (⟨0#usize, o.body⟩ : Place)

theorem answer_outlet_spec (hp : Planned plan request)
    (hbody : ∀ o ∈ plan.program.outlets.val, o.body.val < plan.program.terms.val.length)
    (i : Usize) (hi : i.val < plan.program.outlets.val.length) (a : Answering)
    (ha : AnsweringOk plan.program request i.val a) :
    evaluation.answer_outlet plan request i a ⦃ r =>
      AnsweringOk plan.program request (i.val + 1) r ⦄ := by
  unfold evaluation.answer_outlet
  step as ⟨o, ho⟩
  have hmem : o ∈ plan.program.outlets.val := ho ▸ List.getElem_mem hi
  have he := evaluate_spec hp ha.table ⟨0#usize, o.body⟩ rfl (hbody o hmem)
  step with he as ⟨r, hr, e, hee, hep, hpre⟩
  have hcap := plan.program.outlets.property
  have hlen := ha.length
  have : a.outlets.length < Usize.max := by scalar_tac
  step as ⟨v, hv⟩
  refine ⟨hr, by simp [hv, hlen], fun j o' hj ho' => ?_⟩
  simp only [hv]
  rcases Nat.lt_or_ge j i.val with hl | hl
  · obtain ⟨u, hu, hu'⟩ := ha.outlets j o' hl ho'
    refine ⟨u, by rw [List.getElem?_append_left (by omega), hu], ?_⟩
    obtain ⟨e', hee', hep'⟩ := Option.map_eq_some_iff.mp hu'
    obtain ⟨more, hmore⟩ := hpre
    rw [← hmore, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hee').1, hee']
    simpa using hep'
  · have hji : j = i.val := by omega
    subst hji
    refine ⟨r.entry, by rw [List.getElem?_append_right (by omega), hlen]; simp, ?_⟩
    rw [List.getElem?_eq_getElem hi, ← ho] at ho'
    rw [hee, ← Option.some.inj ho']
    simpa using hep

theorem empty_slots_spec (n : Usize) :
    evaluation.empty_slots n ⦃ r => r.val = List.replicate n.val none ⦄ := by
  unfold evaluation.empty_slots evaluation.empty_slots_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option Usize) × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val = List.replicate q.2.val none)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold evaluation.empty_slots_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hlen : v.val.length = i.val := by rw [hv]; simp
      have : v.length < Usize.max := by scalar_tac
      step as ⟨v', hv'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi', List.replicate_succ']
    · have : i.val = n.val := by scalar_tac
      simpa [this] using hv
  · simp

theorem eval_spec (hp : Planned plan request)
    (hbody : ∀ o ∈ plan.program.outlets.val, o.body.val < plan.program.terms.val.length) :
    evaluation.eval plan request ⦃ answer => IsAnswer plan.program request answer ∧
      answer.entries.val.length ≤ plan.bound.val ⦄ := by
  unfold evaluation.eval
  have hs := empty_slots_spec (alloc.vec.Vec.len plan.program.terms)
  step with hs as ⟨v, hv⟩
  have hloop : evaluation.eval_loop plan.program.parameters plan.program.outlets
      plan.program.terms plan.program.messages plan.limits plan.bound request
      ⟨⟨alloc.vec.Vec.new Entry, v⟩, alloc.vec.Vec.new Usize⟩ 0#usize ⦃ r =>
        AnsweringOk plan.program request plan.program.outlets.val.length r ⦄ := by
    unfold evaluation.eval_loop
    apply loop.spec_decr_nat
      (measure := fun (q : Answering × Usize) => plan.program.outlets.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ plan.program.outlets.val.length ∧
        AnsweringOk plan.program request q.2.val q.1)
    · rintro ⟨a, i⟩ ⟨hi, ha⟩
      unfold evaluation.eval_loop.body
      simp only at hi ha ⊢
      split_ifs with hc
      · have hi' : i.val < plan.program.outlets.val.length := by scalar_tac
        have h := answer_outlet_spec hp hbody i hi' a ha
        step with h as ⟨a', ha'⟩
        step as ⟨i', hi''⟩
        rw [hi'']
        exact ⟨by scalar_tac, ha', by scalar_tac⟩
      · have : i.val = plan.program.outlets.val.length := by scalar_tac
        simpa [this] using ha
    · refine ⟨by simp, ⟨?_, by simp, by simp⟩⟩
      unfold TableIs
      simp only [hv]
      refine ⟨by simp, by simp, by simp, by simp, ?_, by simp, by simp, by simp, by simp⟩
      intro n u h
      have := List.mem_of_getElem? h
      rw [List.mem_replicate] at this
      simp at this
  step with hloop as ⟨a, ha⟩
  have hok := ha.table
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.nodup_iff_injective_get]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.length_map] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map] at hij
    simpa using hok.unique (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
  · exact fun i h r hr => hok.before i _ (List.getElem?_eq_getElem h) r hr
  · intro e he
    obtain ⟨term, ht, places, hrd, hα⟩ := hok.ruled e he
    exact ⟨term, ht, places, hrd, hα _ hok.agree⟩
  · refine ⟨ha.length, fun i o ho => ?_⟩
    exact ha.outlets i o (List.getElem?_eq_some_iff.mp ho).1 ho
  · have := room (ks := []) hok (by simp) (by simp)
    rw [hp.bound]
    simpa using this

/-- `EvalLaw` holds. -/
theorem eval_law : EvalLaw := by
  intro p limits plan request hplan hintake
  rcases plan_law p limits with ⟨ha, plan', hp', hpp, hpl, hpb⟩ | ⟨-, rs, hp', -⟩
  · rw [hplan] at hp'
    simp only [ok.injEq, Planned.Accepted.injEq] at hp'
    subst hp' hpp
    rcases intake_law plan request with ⟨hreq, -⟩ | ⟨-, fs, hf, -⟩
    · have hbody : ∀ o ∈ plan.program.outlets.val, o.body.val < plan.program.terms.val.length :=
        fun o ho => hasType_scope (ha.outlets o ho)
      have hpl : Planned plan request := ⟨⟨ha.size, ha.terms, hreq⟩, hpb⟩
      obtain ⟨answer, h1, h2, h3⟩ := spec_imp_exists (eval_spec hpl hbody)
      exact ⟨answer, h1, h2, h3⟩
    · rw [hintake] at hf
      simp at hf
  · rw [hplan] at hp'
    simp at hp'

end Lemma.Proofs
