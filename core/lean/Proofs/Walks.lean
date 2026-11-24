import Proofs.Table

/-! Walks over operands (`core/src/evaluation/walks.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.walks Specification

theorem demandUntil_length (P : Reading → Prop) (ops : List Reading) :
    (demandUntil P ops).length = ops.length := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    simp only [demandUntil, List.length_cons]
    split_ifs <;> simp [ih]

open Classical in
theorem demandUntil_append (P : Reading → Prop) (ops : List Reading) (a : Reading) :
    demandUntil P (ops ++ [a]) = demandUntil P ops ++ [decide (∀ x ∈ ops, ¬ P x)] := by
  induction ops with
  | nil => simp [demandUntil]
  | cons b ops ih =>
    simp only [demandUntil, List.cons_append]
    split_ifs with h
    · simp [h]
    · rw [ih]; simp [h]

/-- The operands read are a prefix: all of them, or up to the first that stops the walk. -/
theorem readUntil_prefix {P : Reading → Prop} {ops rest : List Reading}
    (hn : ∀ a ∈ ops.dropLast, ¬ P a) (he : rest = [] ∨ ∃ a ∈ ops, P a) :
    readUntil P (ops ++ rest) = ops := by
  induction ops with
  | nil =>
    rcases he with rfl | ⟨a, ha, -⟩
    · rfl
    · simp at ha
  | cons b ops ih =>
    simp only [List.cons_append, readUntil]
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

/-- The operand that stops a walk. -/
def StopsAt : Mode → Reading → Prop
  | .Strict => Reading.Definitive
  | .Junction β => Reading.Decides β
  | .Checks => fun a => a.Settled ∧ (a.Hard ∨ a.Absorbs false)

/-- The operand that ends the demand of a walk. -/
def EndsAt : Mode → Reading → Prop
  | .Strict => Reading.Hard
  | .Junction β => Reading.Absorbs β
  | .Checks => fun a => a.Hard ∨ a.Absorbs false

/-- A walk after the operands it has read. -/
structure WalkAt (mode : Mode) (es : List Entry) (ps : List Place) (w : Walk) : Prop where
  le : w.reads.val.length ≤ ps.length
  first : ∀ a ∈ (readingsOf es w.reads.val).dropLast, ¬ StopsAt mode a
  stopped : w.stopped = true ↔ ∃ a ∈ readingsOf es w.reads.val, StopsAt mode a
  agree : ∀ α, Agree es α → (ps.take w.reads.val.length).map α = readingsOf es w.reads.val
  reads : Reads es w.reads.val ((ps.take w.reads.val.length).zip
    (demandUntil (EndsAt mode) (readingsOf es w.reads.val)))
  demanded : w.demanded = true ↔ ∀ a ∈ readingsOf es w.reads.val, ¬ EndsAt mode a

theorem readingAt_extend {es : List Entry} {i : Nat} (e : Entry) (h : i < es.length) :
    readingAt (es ++ [e]) i = readingAt es i := by
  unfold readingAt
  rw [List.getElem?_append_left h]

theorem readingsOf_extend {es : List Entry} {rs : List Read} (e : Entry)
    (h : InRange es rs) : readingsOf (es ++ [e]) rs = readingsOf es rs := by
  apply List.map_congr_left
  exact fun r hr => readingAt_extend e (h r hr)

theorem WalkAt.inRange {mode : Mode} {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt mode es ps w) : InRange es w.reads.val := h.reads.scope

theorem WalkAt.extend {mode : Mode} {es : List Entry} {ps : List Place} {w : Walk} (e : Entry)
    (h : WalkAt mode es ps w) : WalkAt mode (es ++ [e]) ps w := by
  have hr := readingsOf_extend e h.inRange
  refine ⟨h.le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]; exact h.first
  · rw [hr]; exact h.stopped
  · intro α hα; rw [hr]; exact h.agree α hα.extend
  · rw [hr]; exact h.reads.extend e
  · rw [hr]; exact h.demanded

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table} {mode : Mode}

theorem no_operands_spec (mode : Mode) (es : List Entry) (ps : List Place) :
    evaluation.walks.no_operands ⦃ w => WalkAt mode es ps w ⦄ := by
  unfold evaluation.walks.no_operands
  simp only [spec_ok]
  exact ⟨by simp, by simp [readingsOf], by simp [readingsOf], by simp [readingsOf],
    by simpa using Reads.nil es, by simp [readingsOf]⟩

@[step]
theorem ends_demand_spec (mode : Mode) (a : Analysis) :
    evaluation.walks.ends_demand mode a ⦃ b => b = true ↔ EndsAt mode (reading a) ⦄ := by
  unfold evaluation.walks.ends_demand
  cases mode with
  | Strict => step*; simp_all [EndsAt, Reading.Hard]
  | Junction β => step*; simp_all [EndsAt, Reading.Absorbs, reading]
  | Checks =>
    simp only
    step as ⟨b, hb⟩
    simp only [EndsAt, Reading.Hard, ← hb]
    split_ifs with h
    · simp [h]
    · step as ⟨b', hb'⟩
      rw [hb']
      simp [h, Reading.Absorbs, reading]

@[step]
theorem stops_spec (mode : Mode) (a : Analysis) :
    evaluation.walks.stops mode a ⦃ b => b = true ↔ StopsAt mode (reading a) ⦄ := by
  unfold evaluation.walks.stops
  cases mode with
  | Strict => step*; exact b_post
  | Junction β =>
    simp only
    step as ⟨b, hb⟩
    split_ifs with h
    · step as ⟨b', hb'⟩
      rw [hb', StopsAt, Reading.Decides, Reading.Absorbs, ← hb]
      simp [h, reading]
    · rw [StopsAt, Reading.Decides, ← hb]
      simp [h]
  | Checks =>
    simp only
    step as ⟨b, hb⟩
    simp only [StopsAt, ← hb]
    split_ifs with h
    · step as ⟨b', hb'⟩
      simp only [Reading.Hard, ← hb']
      split_ifs with h'
      · simp [h, h']
      · step as ⟨b2, hb2⟩
        rw [hb2]
        simp [h, h', Reading.Absorbs, reading]
    · simp [h]

theorem add_operand_spec {ps : List Place} {w : Walk} (h : WalkAt mode t.entries.val ps w)
    {u : Usize} {e : Entry} (he : t.entries.val[u.val]? = some e)
    (hlt : w.reads.val.length < ps.length) (hcap : ps.length ≤ Usize.max)
    (hp : ps[w.reads.val.length] = e.place) (hstop : w.stopped = false) :
    evaluation.walks.add_operand t mode u w ⦃ r => WalkAt mode t.entries.val ps r ∧
      r.reads.val.length = w.reads.val.length + 1 ⦄ := by
  classical
  unfold evaluation.walks.add_operand
  obtain ⟨hl, hee⟩ := entry_index he
  step as ⟨e', he'⟩
  rw [hee] at he'
  subst he'
  step as ⟨ended, hended⟩
  step as ⟨stopped, hstopped⟩
  have hroom : w.reads.length < Usize.max := by scalar_tac
  step as ⟨v, hv⟩
  have hnone : ¬ ∃ a ∈ readingsOf t.entries.val w.reads.val, StopsAt mode a := by
    rw [← h.stopped, hstop]; simp
  have hrd : readingsOf t.entries.val (w.reads.val ++ [⟨u, w.demanded⟩]) =
      readingsOf t.entries.val w.reads.val ++ [reading e'.analysis] := by
    simp only [readingsOf, List.map_append, List.map_cons, List.map_nil]
    rw [readingAt_eq he]
  have key : ∀ d : Bool, (d = true ↔ (w.demanded = true ∧ ended = false)) →
      WalkAt mode t.entries.val ps ⟨v, d, stopped⟩ := by
    intro d hd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hv, hrd, List.length_append, List.length_singleton]
    · omega
    · rw [List.dropLast_concat]
      exact fun a ha hx => hnone ⟨a, ha, hx⟩
    · rw [hstopped]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      constructor
      · exact .inr
      · rintro (hx | hx)
        · exact absurd hx hnone
        · exact hx
    · intro α hα
      rw [List.take_succ_eq_append_getElem hlt, List.map_append, h.agree α hα, hp,
        List.map_singleton, hα e' (List.mem_of_getElem? he)]
    · have hlz : (ps.take w.reads.val.length).length =
          (demandUntil (EndsAt mode) (readingsOf t.entries.val w.reads.val)).length := by
        rw [demandUntil_length, List.length_take, readingsOf, List.length_map]; omega
      rw [List.take_succ_eq_append_getElem hlt, demandUntil_append, List.zip_append hlz, hp]
      have hdem : w.demanded =
          decide (∀ x ∈ readingsOf t.entries.val w.reads.val, ¬ EndsAt mode x) := by
        rw [Bool.eq_iff_iff, h.demanded, decide_eq_true_eq]
      rw [← hdem]
      exact h.reads.push he _
    · rw [hd, h.demanded]
      have : ended = false ↔ ¬ EndsAt mode (reading e'.analysis) := by
        rw [← hended, Bool.not_eq_true]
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
    exact ⟨key _ (by simp [hdm]), by simp [hv]⟩
  · simp only [spec_ok]
    exact ⟨key _ (by simp [hdm]), by simp [hv]⟩

/-- A place has no entry. -/
def Absent (plan : Plan) (t : evaluation.table.Table) (pl : Place) : Prop :=
  t.slots.val[slotOf plan.program plan.layout t.frames.val pl]? = some none

/-- A walk over the places reads this one, whatever is known of those without an entry. -/
def WalkNeeds (mode : Mode) (es : List Entry) (ps : List Place) (pl : Place) : Prop :=
  ∀ α, Agree es α → ∃ b, (pl, b) ∈ walkReads α (StopsAt mode) (EndsAt mode) ps

theorem readUntil_past {P : Reading → Prop} {ops : List Reading} (rest : List Reading)
    (h : ∀ a ∈ ops, ¬ P a) : readUntil P (ops ++ rest) = ops ++ readUntil P rest := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    simp only [List.cons_append, readUntil]
    rw [ite_eq_right (h a List.mem_cons_self), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- A walk that has not stopped reads the next place. -/
theorem WalkAt.needs {mode : Mode} {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt mode es ps w) (hlt : w.reads.val.length < ps.length) (hstop : w.stopped = false) :
    WalkNeeds mode es ps ps[w.reads.val.length] := by
  intro α hα
  have hgo : ∀ a ∈ readingsOf es w.reads.val, ¬ StopsAt mode a := fun a ha hs => by
    have := h.stopped.mpr ⟨a, ha, hs⟩
    rw [hstop] at this
    cases this
  have hsplit : ps.map α = readingsOf es w.reads.val ++ (ps.drop w.reads.val.length).map α := by
    conv_lhs => rw [← List.take_append_drop w.reads.val.length ps]
    rw [List.map_append, h.agree α hα]
  unfold walkReads
  have hlen : w.reads.val.length <
      (demandUntil (EndsAt mode) (readUntil (StopsAt mode) (ps.map α))).length := by
    rw [demandUntil_length, hsplit, readUntil_past _ hgo, List.drop_eq_getElem_cons hlt,
      List.map_cons, readUntil, List.length_append]
    simp only [readingsOf, List.length_map]
    split_ifs <;> simp
  refine ⟨(demandUntil (EndsAt mode) (readUntil (StopsAt mode)
    (ps.map α)))[w.reads.val.length], ?_⟩
  rw [List.mem_iff_getElem]
  exact ⟨w.reads.val.length, by rw [List.length_zip]; omega, List.getElem_zip⟩

/-- What a walk ends in. -/
def WalkOk (plan : Plan) (t : evaluation.table.Table) (mode : Mode) (ps : List Place) (w : Walked) : Prop :=
  WalkAt mode t.entries.val ps w.walk ∧
    match w.need with
    | some pl => pl ∈ ps ∧ Absent plan t pl ∧ WalkNeeds mode t.entries.val ps pl
    | none => w.walk.reads.val.length = ps.length ∨ w.walk.stopped = true

theorem walk_operand_spec (hs : Setting plan request owners)
    (hok : TableIs plan request pending t) {ps : List Place} {w : Walk}
    (h : WalkAt mode t.entries.val ps w) (hlt : w.reads.val.length < ps.length)
    (hcap : ps.length ≤ Usize.max) {pl : Place} (hpa : ps[w.reads.val.length] = pl)
    (hv : Valid plan.program t.frames.val pl) (hstop : w.stopped = false) :
    evaluation.walks.walk_operand plan.layout t mode pl w ⦃ r =>
      (∃ pl, r.need = some pl ∧ r.walk = w ∧ pl ∈ ps ∧ Absent plan t pl ∧
        WalkNeeds mode t.entries.val ps pl) ∨
      (r.need = none ∧ WalkAt mode t.entries.val ps r.walk ∧
        r.walk.reads.val.length = w.reads.val.length + 1) ⦄ := by
  unfold evaluation.walks.walk_operand
  have hfind := find_spec hs hok hv
  step with hfind as ⟨f, hf⟩
  cases f with
  | none =>
    simp only [spec_ok]
    exact .inl ⟨_, rfl, trivial, hpa ▸ List.getElem_mem _, hf, hpa ▸ h.needs hlt hstop⟩
  | some u =>
    obtain ⟨e, he, hep⟩ := hf
    have hadd := add_operand_spec h he hlt hcap (hpa.trans hep.symm) hstop
    simp only
    step with hadd as ⟨o', ho', hlen⟩
    exact .inr ⟨ho', hlen⟩

/-- The operands are at these places. -/
structure AreOperands (operands : Operands) (ps : List Place) : Prop where
  count : evaluation.walks.operand_count operands ⦃ n => n.val = ps.length ⦄
  place : ∀ (i : Usize) (h : i.val < ps.length),
    evaluation.walks.operand_place operands i ⦃ pl => pl = ps[i.val] ⦄

theorem AreOperands.length_le {operands : Operands} {ps : List Place}
    (h : AreOperands operands ps) : ps.length ≤ Usize.max := by
  obtain ⟨n, -, hn⟩ := spec_imp_exists h.count
  scalar_tac

theorem AreOperands.nothing : AreOperands .Nothing [] where
  count := by
    unfold evaluation.walks.operand_count
    simp
  place i h := by simp at h

theorem AreOperands.terms (φ : Usize) (terms : Slice Usize) :
    AreOperands (.Terms φ terms) (terms.val.map (⟨φ, ·⟩)) where
  count := by
    unfold evaluation.walks.operand_count
    simp
  place i h := by
    rw [List.length_map] at h
    unfold evaluation.walks.operand_place
    simp only
    step as ⟨a, ha⟩
    simp [ha]

theorem AreOperands.conditions (φ : Usize) (predicates : Slice Predicate) :
    AreOperands (.Conditions φ predicates) (predicates.val.map fun c => ⟨φ, c.condition⟩) where
  count := by
    unfold evaluation.walks.operand_count
    simp
  place i h := by
    rw [List.length_map] at h
    unfold evaluation.walks.operand_place
    simp only
    step as ⟨a, ha⟩
    simp [ha]

/-- These are so many frames, from the first. -/
structure AreFrames (first count : Usize) (ks : List Usize) : Prop where
  length : ks.length = count.val
  each : ∀ j < count.val, ∃ k, ks[j]? = some k ∧ k.val = first.val + j

theorem AreFrames.at {first count : Usize} {ks : List Usize} (h : AreFrames first count ks)
    {j : Nat} (hj : j < ks.length) : ks[j].val = first.val + j := by
  obtain ⟨k, hk, hv⟩ := h.each j (h.length ▸ hj)
  obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hk
  rw [he, hv]

theorem AreFrames.add {first count : Usize} {ks : List Usize} (h : AreFrames first count ks)
    (j : Usize) (hj : j.val < ks.length) : first + j ⦃ k => k = ks[j.val] ⦄ := by
  have hk := h.at hj
  step as ⟨k, hkv⟩
  scalar_tac

theorem AreOperands.frames {first count : Usize} (term : Usize) {ks : List Usize}
    (h : AreFrames first count ks) :
    AreOperands (.Frames first count term) (ks.map (⟨·, term⟩)) where
  count := by
    unfold evaluation.walks.operand_count
    simp [h.length]
  place i hi := by
    rw [List.length_map] at hi
    unfold evaluation.walks.operand_place
    simp only
    have hk := h.add i hi
    step with hk as ⟨k, hke⟩
    simp [hke]

theorem walk_operands_spec (hs : Setting plan request owners)
    (hok : TableIs plan request pending t) {operands : Operands} {ps : List Place}
    (hops : AreOperands operands ps) (hvalid : ∀ pl ∈ ps, Valid plan.program t.frames.val pl)
    {w : Walk} (h : WalkAt mode t.entries.val ps w) :
    evaluation.walks.walk_operands plan.layout t mode operands w ⦃ r => WalkOk plan t mode ps r ⦄ := by
  unfold evaluation.walks.walk_operands
  have hcap := hops.length_le
  have hloop : evaluation.walks.walk_operands_loop plan.layout t mode operands ⟨w, none⟩ ⦃ r =>
      WalkOk plan t mode ps ⟨r.1, r.2⟩ ⦄ := by
    unfold evaluation.walks.walk_operands_loop
    apply loop.spec_decr_nat
      (measure := fun (r : Walked) => (ps.length - r.walk.reads.val.length) * 2 +
        (if r.need = none then 1 else 0))
      (inv := fun r => WalkAt mode t.entries.val ps r.walk ∧
        ∀ pl, r.need = some pl → pl ∈ ps ∧ Absent plan t pl ∧
          WalkNeeds mode t.entries.val ps pl)
    · rintro ⟨w, need⟩ ⟨hw, hneed⟩
      unfold evaluation.walks.walk_operands_loop.body
      simp only at hw hneed ⊢
      cases need with
      | some pl =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
          ite_false, spec_ok]
        exact ⟨hw, hneed pl rfl⟩
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
        have hop : evaluation.walks.has_operand operands w ⦃ b => b = true ↔
            w.reads.val.length < ps.length ∧ w.stopped = false ⦄ := by
          unfold evaluation.walks.has_operand
          have hcount := hops.count
          step with hcount as ⟨n, hn⟩
          split_ifs with hc
          · have hc' : w.reads.val.length < ps.length := by scalar_tac
            simp [hc']
          · have hc' : ¬ w.reads.val.length < ps.length := by scalar_tac
            simp [hc']
        step with hop as ⟨b, hb⟩
        split_ifs with hc
        · obtain ⟨hlt, hstop⟩ := hb.mp hc
          have hplace := hops.place (alloc.vec.Vec.len w.reads) (by simpa using hlt)
          step with hplace as ⟨a, ha⟩
          have hpa : ps[w.reads.val.length] = a := by simp [ha]
          have hav : Valid plan.program t.frames.val a := hpa ▸ hvalid _ (List.getElem_mem _)
          have hro := walk_operand_spec hs hok hw hlt hcap hpa hav hstop
          step with hro as ⟨r, hr⟩
          rcases hr with ⟨pl, hwn, hwo, hwm⟩ | ⟨hwn, hwo, hwl⟩
          · refine ⟨hwo ▸ hw, fun pl' hpl' => ?_, by simp [hwn, hwo]⟩
            rw [hwn] at hpl'
            simp only [Option.some.injEq] at hpl'
            subst hpl'
            exact hwm
          · refine ⟨hwo, by simp [hwn], ?_⟩
            simp only [hwn, ite_true]
            omega
        · simp only [spec_ok]
          refine ⟨hw, ?_⟩
          have hle := hw.le
          simp only
          by_cases hd : w.stopped = true
          · exact .inr hd
          · left
            by_contra hne
            exact hc (hb.mpr ⟨by omega, by simpa using hd⟩)
    · exact ⟨h, by simp⟩
  step with hloop as ⟨o', n', hw⟩
  exact hw

/-- What the operands of a walk that has ended are. -/
theorem WalkAt.ended {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt mode es ps w) (he : w.reads.val.length = ps.length ∨ w.stopped = true) :
    ∃ places, Reads es w.reads.val places ∧ ∀ α, Agree es α →
      Specification.readUntil (StopsAt mode) (ps.map α) = readingsOf es w.reads.val ∧
      walkReads α (StopsAt mode) (EndsAt mode) ps = places := by
  refine ⟨_, h.reads, fun α hα => ?_⟩
  have hsplit : ps.map α = readingsOf es w.reads.val ++
      (ps.drop w.reads.val.length).map α := by
    conv_lhs => rw [← List.take_append_drop w.reads.val.length ps]
    rw [List.map_append, h.agree α hα]
  have hall : Specification.readUntil (StopsAt mode) (ps.map α) = readingsOf es w.reads.val := by
    rw [hsplit]
    apply readUntil_prefix h.first
    rcases he with hn | hn
    · left; rw [hn, List.drop_length, List.map_nil]
    · exact .inr (h.stopped.mp hn)
  refine ⟨hall, ?_⟩
  rw [walkReads, hall]
  symm
  apply zip_take
  rw [demandUntil_length, readingsOf, List.length_map]

theorem WalkAt.readUntil {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt mode es ps w) :
    Specification.readUntil (StopsAt mode) (readingsOf es w.reads.val) = readingsOf es w.reads.val := by
  have := readUntil_prefix (rest := []) h.first (.inl rfl)
  simpa using this

end Lemma.Proofs
