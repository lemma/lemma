import Proofs.Loops
import Proofs.Orders
import Proofs.Sweeps
import Proofs.TypeFunctions

/-! How entries depend on the instant, and the next boundary (`core/src/evaluation/change_points.rs`,
`CORE.md` 10.4). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.change_points Specification

/-! ## Entries -/

/-- The dates of an outcome are valid, and a range has two of them or none. -/
structure DatesOk (o : Outcome) : Prop where
  date : ∀ d, o = .Value (.Item (.Date d)) → Calendar.ValidDate d
  range : ∀ x, o = .Value (.Item (.Range x)) →
    (∃ a b, x.lower = .Date a ∧ x.upper = .Date b ∧ Calendar.ValidDate a ∧
      Calendar.ValidDate b) ∨ ((∀ a, x.lower ≠ .Date a) ∧ ∀ b, x.upper ≠ .Date b)

/-- What is known of the entries of a sweep. -/
structure EntriesOk (p : Program) (entries : List Entry) : Prop where
  before : ∀ (i : Nat) e, entries[i]? = some e → ∀ r ∈ e.reads.val, r.entry.val < i
  term : ∀ e ∈ entries, ∃ node, p.terms.val[e.place.term.val]? = some node
  dates : ∀ e ∈ entries, DatesOk e.analysis.outcome

theorem end_date {p : Program} {frames : List Frame} {n : Nat} {e : End} {T : Base}
    (h : ItemIs p frames n (endItem e) T) (hT : baseKind T = some .Date) :
    ∃ d, e = .Date d ∧ Calendar.ValidDate d := by
  cases e with
  | Date d => cases h with
    | date _ hv => exact ⟨d, rfl, hv⟩
  | Number q => cases h with
    | number hk => simp [hT] at hk
  | Ratio q => cases h with
    | ratio hk => simp [hT] at hk
  | Time t => cases h with
    | time hk => simp [hT] at hk
  | Measure m => cases h with
    | measure _ _ _ => simp [baseKind] at hT

theorem date_kind {p : Program} {frames : List Frame} {n : Nat} {d : math.calendar.Date} {T : Base}
    (h : ItemIs p frames n (.Date d) T) : baseKind T = some .Date ∧ Calendar.ValidDate d := by
  cases h with
  | date hk hv => exact ⟨hk, hv⟩

theorem typed_dates {p : Program} {frames : List Frame} {k : Key} {o : Outcome} {T : Ty}
    (h : OutcomeIs p frames k o T) : DatesOk o := by
  constructor
  · intro d hd
    cases h _ hd with
    | item _ hi => exact (date_kind hi).2
  · intro x hx
    cases h _ hx with
    | item _ hi =>
      generalize T.base = B at hi
      cases hi with
      | @range _ E h1 h2 _ =>
        by_cases hE : baseKind (endBase E) = some .Date
        · obtain ⟨a, ha, hva⟩ := end_date h1 hE
          obtain ⟨b, hb, hvb⟩ := end_date h2 hE
          exact .inl ⟨a, b, ha, hb, hva, hvb⟩
        · refine .inr ⟨fun a ha => hE ?_, fun b hb => hE ?_⟩
          · rw [ha] at h1
            exact (date_kind h1).1
          · rw [hb] at h2
            exact (date_kind h2).1

theorem TableOk.entriesOk {plan : Plan} {request : Request} {t : evaluation.table.Table}
    (h : TableIs plan request [] t) : EntriesOk plan.program t.entries.val := by
  refine ⟨h.before, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨node, hn, -⟩ := h.ruled e he
    exact ⟨node, hn⟩
  · obtain ⟨f, n, -, hn, -⟩ := h.valid e he
    exact typed_dates (h.typed e he n hn)

/-! ## Dependences -/

def depOf : Dependence → Dep
  | .Independent => .independent
  | .Clock => .clock
  | .Steps => .steps

/-- The dependences of entries, as in the rules. -/
def depsOf (ds : Slice Dependence) : List Dep := ds.val.map depOf

/-- The reads are of entries with a dependence. -/
def Reach (ds : Slice Dependence) (rs : Slice Read) : Prop :=
  ∀ r ∈ rs.val, r.entry.val < ds.val.length

theorem is_clock_spec (d : Dependence) :
    evaluation.change_points.is_clock d ⦃ b => b = true ↔ depOf d = .clock ⦄ := by
  cases d <;> simp [evaluation.change_points.is_clock, depOf]

theorem is_independent_spec (d : Dependence) :
    evaluation.change_points.is_independent d ⦃ b => b = true ↔ depOf d = .independent ⦄ := by
  cases d <;> simp [evaluation.change_points.is_independent, depOf]

theorem read_dependence_spec {ds : Slice Dependence} {rs : Slice Read} (h : Reach ds rs)
    (i : Usize) (hi : i.val < rs.val.length) : evaluation.change_points.read_dependence ds rs i
      ⦃ d => (readDeps (depsOf ds) rs.val)[i.val]? = some (depOf d) ⦄ := by
  unfold evaluation.change_points.read_dependence
  step as ⟨r, hr⟩
  have hm := h r (hr ▸ List.getElem_mem hi)
  step as ⟨d, hd⟩
  simp [readDeps, depsOf, List.getElem?_eq_getElem hi, ← hr, List.getElem?_eq_getElem hm, hd]

theorem readDeps_length (ds : List Dep) (rs : List Read) :
    (readDeps ds rs).length = rs.length := by simp [readDeps]

theorem mem_iff_index {α : Type} {l : List α} {a : α} :
    a ∈ l ↔ ∃ i, i < l.length ∧ l[i]? = some a := by
  rw [List.mem_iff_getElem?]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, (List.getElem?_eq_some_iff.mp hi).1, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩

theorem reads_clock_spec {ds : Slice Dependence} {rs : Slice Read} (h : Reach ds rs) :
    evaluation.change_points.reads_clock ds rs ⦃ b => b = true ↔ Dep.clock ∈ readDeps (depsOf ds) rs.val ⦄ := by
  unfold evaluation.change_points.reads_clock
  refine spec_mono (any_loop_spec (Slice.len rs)
    (fun i => do
      let d ← evaluation.change_points.read_dependence ds rs i
      evaluation.change_points.is_clock d)
    (P := fun i => (readDeps (depsOf ds) rs.val)[i]? = some .clock)
    (fun i hi => by
      step with read_dependence_spec h i (by simpa using hi) as ⟨d, hd⟩
      refine spec_mono (is_clock_spec d) fun b hb => ?_
      rw [hb, hd]
      simp)) fun b hb => ?_
  rw [hb, mem_iff_index, readDeps_length]
  simp

theorem reads_dependent_spec {ds : Slice Dependence} {rs : Slice Read} (h : Reach ds rs) :
    evaluation.change_points.reads_dependent ds rs
      ⦃ b => b = true ↔ ∃ d ∈ readDeps (depsOf ds) rs.val, d ≠ .independent ⦄ := by
  unfold evaluation.change_points.reads_dependent
  refine spec_mono (any_loop_spec (Slice.len rs)
    (fun i => do
      let d ← evaluation.change_points.read_dependence ds rs i
      let b ← evaluation.change_points.is_independent d
      ok (¬ b))
    (P := fun i => ∃ d, (readDeps (depsOf ds) rs.val)[i]? = some d ∧ d ≠ .independent)
    (fun i hi => by
      step with read_dependence_spec h i (by simpa using hi) as ⟨d, hd⟩
      step with is_independent_spec d as ⟨b, hb⟩
      rw [hd]
      simp [← hb])) fun b hb => ?_
  rw [hb]
  constructor
  · rintro ⟨i, -, d, hd, hne⟩
    exact ⟨d, List.mem_of_getElem? hd, hne⟩
  · rintro ⟨d, hm, hne⟩
    obtain ⟨i, hi, hd⟩ := mem_iff_index.mp hm
    rw [readDeps_length] at hi
    exact ⟨i, by simpa using hi, d, hd, hne⟩

theorem two_of {α : Type} {l : List α} {x y : α} (h : l.length = 2) (hx : l[0]? = some x)
    (hy : l[1]? = some y) : l = [x, y] := by
  match l, h with
  | [a, b], _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    rw [hx, hy]

theorem is_clock_first_spec {ds : Slice Dependence} {rs : Slice Read} (h : Reach ds rs) :
    evaluation.change_points.is_clock_first ds rs
      ⦃ b => b = true ↔ readDeps (depsOf ds) rs.val = [.clock, .independent] ⦄ := by
  unfold evaluation.change_points.is_clock_first
  simp only
  have hlen := readDeps_length (depsOf ds) rs.val
  split_ifs with hc
  · have h2 : rs.val.length = 2 := by
      have := congrArg UScalar.val hc
      simpa using this
    step with read_dependence_spec h 0#usize (by simp; omega) as ⟨d, hd⟩
    step with is_clock_spec d as ⟨b, hb⟩
    split_ifs with hb'
    · step with read_dependence_spec h 1#usize (by simp; omega) as ⟨d1, hd1⟩
      refine spec_mono (is_independent_spec d1) fun b1 hb1 => ?_
      rw [two_of (by omega) hd hd1, hb.mp hb', hb1]
      simp
    · rw [spec_ok]
      simp only [Bool.false_eq_true, false_iff]
      intro hr
      rw [hr] at hd
      exact hb' (hb.mpr (by simpa using hd.symm))
  · rw [spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    intro hr
    rw [hr] at hlen
    exact hc (UScalar.eq_of_val_eq (by simpa using hlen.symm))

theorem is_clock_second_spec {ds : Slice Dependence} {rs : Slice Read} (h : Reach ds rs) :
    evaluation.change_points.is_clock_second ds rs
      ⦃ b => b = true ↔ readDeps (depsOf ds) rs.val = [.independent, .clock] ⦄ := by
  unfold evaluation.change_points.is_clock_second
  simp only
  have hlen := readDeps_length (depsOf ds) rs.val
  split_ifs with hc
  · have h2 : rs.val.length = 2 := by
      have := congrArg UScalar.val hc
      simpa using this
    step with read_dependence_spec h 0#usize (by simp; omega) as ⟨d, hd⟩
    step with is_independent_spec d as ⟨b, hb⟩
    split_ifs with hb'
    · step with read_dependence_spec h 1#usize (by simp; omega) as ⟨d1, hd1⟩
      refine spec_mono (is_clock_spec d1) fun b1 hb1 => ?_
      rw [two_of (by omega) hd hd1, hb.mp hb', hb1]
      simp
    · rw [spec_ok]
      simp only [Bool.false_eq_true, false_iff]
      intro hr
      rw [hr] at hd
      exact hb' (hb.mpr (by simpa using hd.symm))
  · rw [spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    intro hr
    rw [hr] at hlen
    exact hc (UScalar.eq_of_val_eq (by simpa using hlen.symm))

theorem is_member_spec (op : Operator) : evaluation.change_points.is_member op ⦃ b => b = true ↔ op = .Member ⦄ := by
  cases op <;> simp [evaluation.change_points.is_member]

theorem comparison_not_member {op : Operator} (h : Comparison op) : op ≠ .Member := by
  rintro rfl
  simp [Comparison] at h

theorem is_boundary_spec (op : Operator) {ds : Slice Dependence} {rs : Slice Read}
    (h : Reach ds rs) : evaluation.change_points.is_boundary op ds rs
      ⦃ b => b = true ↔ IsBoundary op (readDeps (depsOf ds) rs.val) ⦄ := by
  unfold evaluation.change_points.is_boundary IsBoundary
  step with is_comparison_spec op as ⟨b, hb⟩
  split_ifs with hc
  · have hop := hb.mp hc
    have hm := comparison_not_member hop
    step with is_clock_first_spec h as ⟨b1, hb1⟩
    split_ifs with h1
    · simp [hop, hb1.mp h1]
    · have h1' : ¬ readDeps (depsOf ds) rs.val = [.clock, .independent] :=
        fun hx => h1 (hb1.mpr hx)
      step with is_clock_second_spec h as ⟨b2, hb2⟩
      split_ifs with h2
      · simp [hop, hb2.mp h2]
      · have h2' : ¬ readDeps (depsOf ds) rs.val = [.independent, .clock] :=
          fun hx => h2 (hb2.mpr hx)
        step with is_member_spec op as ⟨b3, hb3⟩
        split_ifs with h3
        · exact absurd (hb3.mp h3) hm
        · simp [h1', h2', hm]
  · have hop : ¬ Comparison op := fun hx => hc (hb.mpr hx)
    step with is_member_spec op as ⟨b3, hb3⟩
    split_ifs with h3
    · refine spec_mono (is_clock_first_spec h) fun b1 hb1 => ?_
      rw [hb1]
      exact ⟨fun hr => .inr ⟨hb3.mp h3, hr⟩, fun hr => hr.elim (fun hx => absurd hx.1 hop) (·.2)⟩
    · have h3' : ¬ op = .Member := fun hx => h3 (hb3.mpr hx)
      simp [hop, h3']

theorem passed_spec {ds : Slice Dependence} {rs : Slice Read} (h : Reach ds rs) :
    evaluation.change_points.passed ds rs
      ⦃ r => r.map depOf = Specification.passed (readDeps (depsOf ds) rs.val) ⦄ := by
  unfold evaluation.change_points.passed Specification.passed
  step with reads_clock_spec h as ⟨b, hb⟩
  by_cases hx : Dep.clock ∈ readDeps (depsOf ds) rs.val
  · rw [ite_eq_left (hb.mpr hx), ite_eq_left hx]
    simp
  rw [ite_eq_right fun hc => hx (hb.mp hc), ite_eq_right hx]
  step with reads_dependent_spec h as ⟨b1, hb1⟩
  have hiff : b1 = true ↔ Dep.steps ∈ readDeps (depsOf ds) rs.val := by
    rw [hb1]
    constructor
    · rintro ⟨d, hm, hne⟩
      cases d with
      | independent => exact absurd rfl hne
      | clock => exact absurd hm hx
      | steps => exact hm
    · intro hm
      exact ⟨_, hm, by simp⟩
  by_cases h1 : Dep.steps ∈ readDeps (depsOf ds) rs.val
  · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]
    simp [depOf]
  · rw [ite_eq_right fun hc => h1 (hiff.mp hc), ite_eq_right h1]
    simp [depOf]

theorem implicit_dependence_spec {ds : Slice Dependence} {rs : Slice Read} (h : Reach ds rs) :
    evaluation.change_points.implicit_dependence ds rs ⦃ r => r.map depOf =
      if Dep.clock ∈ readDeps (depsOf ds) rs.val then some .clock
      else Specification.passed (readDeps (depsOf ds) rs.val) ⦄ := by
  unfold evaluation.change_points.implicit_dependence
  step with reads_clock_spec h as ⟨b, hb⟩
  split_ifs with hc hx hx
  · simp [depOf]
  · exact absurd (hb.mp hc) hx
  · exact absurd (hb.mpr hx) hc
  · exact passed_spec h

open Classical in
theorem primitive_dependence_spec (op : Operator) {ds : Slice Dependence} {rs : Slice Read}
    (h : Reach ds rs) : evaluation.change_points.primitive_dependence op ds rs ⦃ r => r.map depOf =
      if IsBoundary op (readDeps (depsOf ds) rs.val) then some .steps
      else Specification.passed (readDeps (depsOf ds) rs.val) ⦄ := by
  unfold evaluation.change_points.primitive_dependence
  step with is_boundary_spec op h as ⟨b, hb⟩
  split_ifs with hc hx hx
  · simp [depOf]
  · exact absurd (hb.mp hc) hx
  · exact absurd (hb.mpr hx) hc
  · exact passed_spec h

theorem entry_dependence_spec {p : Program} {e : Entry} {node : Node}
    (hn : p.terms.val[e.place.term.val]? = some node) {ds : Slice Dependence}
    (h : ∀ r ∈ e.reads.val, r.entry.val < ds.val.length) :
    evaluation.change_points.entry_dependence p e ds ⦃ r => r.map depOf = entryDep p (depsOf ds) e ⦄ := by
  unfold evaluation.change_points.entry_dependence entryDep
  have hr : Reach ds (alloc.vec.Vec.deref e.reads) := by
    intro r hm
    exact h r (by simpa using hm)
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hn
  step as ⟨n, hn'⟩
  rw [he] at hn'
  subst hn'
  simp only [hn, Option.map_some]
  have hp := passed_spec hr
  have hi := implicit_dependence_spec hr
  rw [deref_val] at hp hi
  cases ht : n.term with
  | Instant => simp [depOf]
  | Implicit g => exact hi
  | Primitive op es =>
    have hq := primitive_dependence_spec op hr
    rw [deref_val] at hq
    exact hq
  | _ => exact hp

/-! ## The dependences of all entries -/

/-- The dependences of the first entries. -/
def DepsTo (p : Program) (entries : List Entry) (ds : List Dep) (n : Nat) : Prop :=
  ∀ (i : Nat) e, i < n → entries[i]? = some e → entryDep p ds e = ds[i]?

theorem entryDep_congr {p : Program} {ds ds' : List Dep} {e : Entry}
    (h : ∀ r ∈ e.reads.val, ds[r.entry.val]? = ds'[r.entry.val]?) :
    entryDep p ds e = entryDep p ds' e := by
  have : readDeps ds e.reads.val = readDeps ds' e.reads.val := by
    unfold readDeps
    exact List.map_congr_left fun r hr => by rw [h r hr]
  unfold entryDep
  rw [this]

/-- There is one way that the first entries depend on the instant. -/
theorem deps_unique {p : Program} {entries : List Entry} (he : EntriesOk p entries)
    {ds ds' : List Dep} {n : Nat} (hn : n ≤ entries.length) (h : DepsTo p entries ds n)
    (h' : DepsTo p entries ds' n) : ∀ i, i < n → ds[i]? = ds'[i]? := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hx := List.getElem?_eq_getElem (l := entries) (i := i) (by omega)
    rw [← h i _ hi hx, ← h' i _ hi hx]
    refine entryDep_congr fun r hr => ?_
    have := he.before i _ hx r hr
    exact ih _ this (by omega)

/-- How entries depend on the instant, or that some entry is unsegmented. -/
def DepsOk (p : Program) (entries : List Entry) (n : Nat) :
    Option (alloc.vec.Vec Dependence) → Prop
  | none => ∀ ds, ¬ AreDeps p entries ds
  | some ds => ds.val.length = n ∧ DepsTo p entries (ds.val.map depOf) n

theorem next_dependence_spec {p : Program} {entries : Slice Entry}
    (he : EntriesOk p entries.val) {all : Option (alloc.vec.Vec Dependence)} (i : Usize)
    (hi : i.val < entries.val.length) (h : DepsOk p entries.val i.val all) :
    evaluation.change_points.next_dependence p entries all i ⦃ r => DepsOk p entries.val (i.val + 1) r ⦄ := by
  unfold evaluation.change_points.next_dependence
  cases all with
  | none =>
    simp only [spec_ok]
    exact h
  | some ds =>
    obtain ⟨hlen, hto⟩ := h
    simp only
    step as ⟨e, hee⟩
    have hget : entries.val[i.val]? = some e := by rw [List.getElem?_eq_getElem hi, hee]
    have hmem := List.mem_of_getElem? hget
    obtain ⟨node, hn⟩ := he.term e hmem
    have hdeps : depsOf (alloc.vec.Vec.deref ds) = ds.val.map depOf := by simp [depsOf]
    step with entry_dependence_spec hn (ds := alloc.vec.Vec.deref ds) (by
      intro r hr
      have := he.before i.val e hget r hr
      simpa [hlen] using this) as ⟨o, ho⟩
    rw [hdeps] at ho
    unfold evaluation.change_points.with_dependence
    cases o with
    | none =>
      simp only [spec_ok]
      intro ds' hds'
      have hto' : DepsTo p entries.val ds' i.val := fun j e' _ hj => hds'.2 j e' hj
      have huniq := deps_unique he (by omega) hto hto'
      have hdep := hds'.2 i.val e hget
      rw [← entryDep_congr (ds := ds.val.map depOf) fun r hr =>
        huniq _ (he.before i.val e hget r hr), ← ho, List.getElem?_eq_getElem
        (by rw [hds'.1]; exact hi)] at hdep
      simp at hdep
    | some d =>
      simp only
      have hmax := entries.property
      have : ds.length < Usize.max := by scalar_tac
      step as ⟨ds1, hds1⟩
      refine ⟨by simp [hds1, hlen], fun j e' hj hje => ?_⟩
      have hcong : entryDep p (ds1.val.map depOf) e' = entryDep p (ds.val.map depOf) e' := by
        refine entryDep_congr fun r hr => ?_
        have := he.before j e' hje r hr
        rw [hds1, List.map_append, List.getElem?_append_left (by simp; omega)]
      rw [hcong, hds1, List.map_append]
      rcases Nat.lt_or_ge j i.val with hl | hl
      · rw [List.getElem?_append_left (by simp; omega)]
        exact hto j e' hl hje
      · have hji : j = i.val := by omega
        subst hji
        rw [hget] at hje
        obtain rfl := Option.some.inj hje
        rw [List.getElem?_append_right (by simp; omega), ← ho]
        simp [hlen]

/-- 10.4: how every entry depends on the instant, or that some entry is unsegmented. -/
theorem entry_dependences_spec {p : Program} {entries : Slice Entry}
    (he : EntriesOk p entries.val) : evaluation.change_points.entry_dependences p entries ⦃ r =>
      match r with
      | none => ∀ ds, ¬ AreDeps p entries.val ds
      | some ds => AreDeps p entries.val (ds.val.map depOf) ⦄ := by
  have hloop : evaluation.change_points.entry_dependences p entries
      ⦃ r => DepsOk p entries.val entries.val.length r ⦄ := by
    unfold evaluation.change_points.entry_dependences evaluation.change_points.entry_dependences_loop
    apply loop.spec_decr_nat
      (measure := fun (q : Option (alloc.vec.Vec Dependence) × Usize) =>
        entries.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ entries.val.length ∧ DepsOk p entries.val q.2.val q.1)
    · rintro ⟨all, i⟩ ⟨hi, h⟩
      unfold evaluation.change_points.entry_dependences_loop.body
      simp only at hi h ⊢
      split_ifs with hc
      · have hi' : i.val < entries.val.length := by scalar_tac
        step with next_dependence_spec he i hi' h as ⟨all', h'⟩
        step as ⟨i', hi''⟩
        rw [hi'']
        exact ⟨by scalar_tac, h', by scalar_tac⟩
      · have : i.val = entries.val.length := by scalar_tac
        rw [spec_ok, ← this]
        exact h
    · exact ⟨by simp, by simp, fun i e hi => by simp at hi⟩
  refine spec_mono hloop fun r hr => ?_
  cases r with
  | none => exact hr
  | some ds =>
    refine ⟨by simp [hr.1], fun i e hie => ?_⟩
    exact hr.2 i e (List.getElem?_eq_some_iff.mp hie).1 hie

theorem sweeps_clock_spec (ds : Slice Dependence) (swept : Slice Usize)
    (h : ∀ n ∈ swept.val, n.val < ds.val.length) : evaluation.change_points.sweeps_clock ds swept
      ⦃ b => b = true ↔ ∃ n ∈ swept.val, (depsOf ds)[n.val]? = some .clock ⦄ := by
  unfold evaluation.change_points.sweeps_clock
  refine spec_mono (any_loop_spec (Slice.len swept) (evaluation.change_points.is_swept_clock ds swept)
    (P := fun i => ∃ n, swept.val[i]? = some n ∧ (depsOf ds)[n.val]? = some .clock)
    (fun i hi => by
      unfold evaluation.change_points.is_swept_clock
      have hi' : i.val < swept.val.length := by simpa using hi
      step as ⟨n, hn⟩
      have hnl := h n (hn ▸ List.getElem_mem hi')
      step as ⟨d, hd⟩
      refine spec_mono (is_clock_spec d) fun b hb => ?_
      simp [hb, List.getElem?_eq_getElem hi', ← hn, depsOf, List.getElem?_eq_getElem hnl, hd])) fun b hb => ?_
  rw [hb]
  constructor
  · rintro ⟨i, -, n, hn, hc⟩
    exact ⟨n, List.mem_of_getElem? hn, hc⟩
  · rintro ⟨n, hm, hc⟩
    obtain ⟨i, hi, hn⟩ := mem_iff_index.mp hm
    exact ⟨i, by simpa using hi, n, hn, hc⟩

/-! ## Boundaries -/

/-- The next of some instants after a date, in its offset. -/
def NextOf (P : Int → Prop) (s : math.calendar.Date) : Option math.calendar.Date → Prop
  | some d => P (Calendar.instant d) ∧
      ShiftedBy s (Calendar.instant d - Calendar.instant s) d ∧
      Calendar.instant s < Calendar.instant d ∧
      ∀ n, P n → Calendar.instant s < n → Calendar.instant d ≤ n
  | none => ∀ n, P n → Calendar.instant s < n →
      ¬ ∃ d, ShiftedBy s (n - Calendar.instant s) d

theorem nextOf_iff {p : Program} {entries : List Entry} {ds : List Dep} {s : math.calendar.Date}
    {o : Option math.calendar.Date} : NextOf (Boundary p entries ds) s o ↔ IsNext p entries ds s o := by
  cases o <;> exact Iff.rfl

theorem NextOf.congr {P Q : Int → Prop} {s : math.calendar.Date} {o : Option math.calendar.Date}
    (h : NextOf P s o) (hpq : ∀ n, P n ↔ Q n) : NextOf Q s o := by
  have : P = Q := funext fun n => propext (hpq n)
  exact this ▸ h

theorem nextOf_none {P : Int → Prop} {s : math.calendar.Date} (h : ∀ n, ¬ P n) : NextOf P s none :=
  fun n hn => absurd hn (h n)

/-- A date that is moved by less is representable too. -/
theorem shifted_between {s d : math.calendar.Date} {m k : Int} (hs : Calendar.ValidDate s)
    (hd : ShiftedBy s k d) (h0 : 0 ≤ m) (hm : m ≤ k) : ∃ e, ShiftedBy s m e := by
  have h1 := hs.low
  have h2 := hd.valid.high
  have h3 := hd.instant
  have h4 := hd.offset
  unfold Calendar.instant at h3
  rw [h4] at h3
  unfold Calendar.days at h2
  obtain ⟨w, hw⟩ : ∃ w : I64, w.val = Calendar.wall s + m :=
    ⟨IScalar.ofIntCore (Calendar.wall s + m) (by scalar_tac), by simp⟩
  obtain ⟨o, hov⟩ : ∃ o : I64, o.val = Calendar.offset s := by
    cases s <;> exact ⟨_, rfl⟩
  refine ⟨.Instant w o, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · rw [Calendar.wall_instant]; omega
  · rw [Calendar.wall_instant]; unfold Calendar.days; omega
  · rw [Calendar.offset_instant, hov]; exact hs.offset
  · simp [Calendar.IsDay]
  · rw [Calendar.offset_instant, hov]
  · unfold Calendar.instant
    rw [Calendar.wall_instant, Calendar.offset_instant, hov]
    omega

theorem less_of {o : math.orders.Order} {a b : Int} (h : orderingOf o = compare a b) :
    math.orders.is_less o ⦃ r => r = true ↔ a < b ⦄ := by
  unfold math.orders.is_less
  rw [← compare_lt_iff_lt, ← h]
  cases o <;> simp [orderingOf]

theorem greater_of {o : math.orders.Order} {a b : Int} (h : orderingOf o = compare a b) :
    math.orders.is_greater o ⦃ r => r = true ↔ b < a ⦄ := by
  unfold math.orders.is_greater
  rw [← compare_gt_iff_gt, ← h]
  cases o <;> simp [orderingOf]

theorem earlier_than_spec {a b : math.calendar.Date} (ha : Calendar.ValidDate a)
    (hb : Calendar.ValidDate b) : evaluation.change_points.earlier_than a (some b) ⦃ r =>
      (r = b ∧ Calendar.instant b < Calendar.instant a) ∨
      (r = a ∧ Calendar.instant a ≤ Calendar.instant b) ⦄ := by
  unfold evaluation.change_points.earlier_than
  simp only
  step with dates_compare_dates_spec hb ha as ⟨o, ho⟩
  step with less_of ho as ⟨c, hc⟩
  split_ifs with h
  · rw [spec_ok]
    exact .inl ⟨rfl, hc.mp h⟩
  · rw [spec_ok]
    have : ¬ Calendar.instant b < Calendar.instant a := fun hx => h (hc.mpr hx)
    exact .inr ⟨rfl, by omega⟩

/-- The next of two kinds of instants. -/
theorem earlier_spec {P Q : Int → Prop} {s : math.calendar.Date} (hs : Calendar.ValidDate s)
    {a b : Option math.calendar.Date} (ha : NextOf P s a) (hb : NextOf Q s b) :
    evaluation.change_points.earlier a b ⦃ r => NextOf (fun n => P n ∨ Q n) s r ⦄ := by
  unfold evaluation.change_points.earlier
  cases a with
  | none =>
    simp only [spec_ok]
    cases b with
    | none =>
      rintro n (hn | hn) hlt
      · exact ha n hn hlt
      · exact hb n hn hlt
    | some d =>
      obtain ⟨h1, h2, h3, h4⟩ := hb
      refine ⟨.inr h1, h2, h3, ?_⟩
      rintro n (hn | hn) hlt
      · by_contra hc
        exact ha n hn hlt (shifted_between hs h2 (by omega) (by omega))
      · exact h4 n hn hlt
  | some x =>
    simp only
    obtain ⟨h1, h2, h3, h4⟩ := ha
    cases b with
    | none =>
      have hx : evaluation.change_points.earlier_than x none ⦃ r => r = x ⦄ := (spec_ok x).mpr rfl
      step with hx as ⟨r, hr⟩
      subst hr
      refine ⟨.inl h1, h2, h3, ?_⟩
      rintro n (hn | hn) hlt
      · exact h4 n hn hlt
      · by_contra hc
        exact hb n hn hlt (shifted_between hs h2 (by omega) (by omega))
    | some y =>
      obtain ⟨q1, q2, q3, q4⟩ := hb
      step with earlier_than_spec h2.valid q2.valid as ⟨d, hd⟩
      rcases hd with ⟨rfl, hlt⟩ | ⟨rfl, hle⟩
      · refine ⟨.inr q1, q2, q3, ?_⟩
        rintro n (hn | hn) hn'
        · have := h4 n hn hn'
          omega
        · exact q4 n hn hn'
      · refine ⟨.inl h1, h2, h3, ?_⟩
        rintro n (hn | hn) hn'
        · exact h4 n hn hn'
        · have := q4 n hn hn'
          omega

/-- The instant of a date, after another. -/
theorem sweeps_after_spec {s d : math.calendar.Date} (hs : Calendar.ValidDate s)
    (hd : Calendar.ValidDate d) :
      evaluation.change_points.after s d ⦃ r => NextOf (· = Calendar.instant d) s r ⦄ := by
  unfold evaluation.change_points.after
  step with dates_compare_dates_spec hd hs as ⟨o, ho⟩
  step with greater_of ho as ⟨b, hb⟩
  split_ifs with hc
  · have hlt := hb.mp hc
    step with Calendar.span_micros_spec s d hs hd as ⟨n, hn⟩
    refine spec_mono (Calendar.shift_micros_spec s n hs) fun r hr => ?_
    cases r with
    | none =>
      rintro m rfl - ⟨e, he⟩
      exact hr e he.valid he.offset (by rw [hn]; exact he.instant)
    | some e =>
      obtain ⟨h1, h2, h3, h4⟩ := hr
      have : Calendar.instant e = Calendar.instant d := by omega
      refine ⟨this, ⟨h1, h2, h3, by omega⟩, by omega, ?_⟩
      rintro m rfl -
      omega
  · rw [spec_ok]
    rintro m rfl hm
    exact absurd (hb.mpr hm) hc

/-- The instant that follows that of a date, after another. -/
theorem sweeps_past_spec {s d : math.calendar.Date} (hs : Calendar.ValidDate s)
    (hd : Calendar.ValidDate d) :
      evaluation.change_points.past s d ⦃ r => NextOf (· = Calendar.instant d + 1) s r ⦄ := by
  unfold evaluation.change_points.past
  step with dates_compare_dates_spec hd hs as ⟨o, ho⟩
  step with less_of ho as ⟨b, hb⟩
  split_ifs with hc
  · have hlt := hb.mp hc
    rw [spec_ok]
    rintro m rfl hm
    omega
  · have hge : ¬ Calendar.instant d < Calendar.instant s := fun hx => hc (hb.mpr hx)
    step with Calendar.span_micros_spec s d hs hd as ⟨n, hn⟩
    step with Calendar.shift_micros_spec s n hs as ⟨x, hx⟩
    unfold evaluation.change_points.following
    cases x with
    | none =>
      simp only [spec_ok]
      rintro m rfl - ⟨e, he⟩
      obtain ⟨e', he'⟩ := shifted_between (m := n.val) hs he (by omega) (by omega)
      exact hx e' he'.valid he'.offset he'.instant
    | some e =>
      obtain ⟨h1, h2, h3, h4⟩ := hx
      simp only
      refine spec_mono (Calendar.shift_micros_spec e 1#i64 h1) fun r hr => ?_
      cases r with
      | none =>
        rintro m rfl - ⟨f, hf⟩
        refine hr f hf.valid (hf.offset.trans h3.symm) ?_
        have := hf.instant
        simp
        omega
      | some f =>
        obtain ⟨q1, q2, q3, q4⟩ := hr
        have : Calendar.instant f = Calendar.instant d + 1 := by
          simp at q4
          omega
        refine ⟨this, ⟨q1, q2, q3.trans h3, by omega⟩, by omega, ?_⟩
        rintro m rfl -
        omega

theorem boundary_at_spec {s d : math.calendar.Date} (hs : Calendar.ValidDate s)
    (hd : Calendar.ValidDate d) (itself : Bool) : evaluation.change_points.boundary_at itself s d ⦃ r =>
      NextOf (· = if itself then Calendar.instant d else Calendar.instant d + 1) s r ⦄ := by
  unfold evaluation.change_points.boundary_at
  cases itself
  · exact sweeps_past_spec hs hd
  · exact sweeps_after_spec hs hd

/-- The next instant at which a comparison with a date changes. -/
theorem comparison_boundary_spec {op : Operator} (ho : Comparison op) (first : Bool)
    {s d : math.calendar.Date} (hs : Calendar.ValidDate s) (hd : Calendar.ValidDate d) :
    evaluation.change_points.comparison_boundary op first s d
      ⦃ r => NextOf (Changes op first (Calendar.instant d)) s r ⦄ := by
  unfold evaluation.change_points.comparison_boundary
  unfold Comparison at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact boundary_at_spec hs hd first
  · refine spec_mono (boundary_at_spec hs hd (!first)) fun r hr => hr.congr fun n => ?_
    cases first <;> simp [Changes]
  · refine spec_mono (boundary_at_spec hs hd (!first)) fun r hr => hr.congr fun n => ?_
    cases first <;> simp [Changes]
  · exact boundary_at_spec hs hd first
  · simp only
    step with sweeps_after_spec hs hd as ⟨a, ha⟩
    step with sweeps_past_spec hs hd as ⟨b, hb⟩
    exact earlier_spec hs ha hb

theorem outcome_boundary_spec {op : Operator} (ho : Comparison op) (first : Bool)
    {s : math.calendar.Date} (hs : Calendar.ValidDate s) {o : Outcome} (hd : DatesOk o) :
    evaluation.change_points.outcome_boundary op first s o ⦃ r => NextOf (fun n => ∃ d,
      out o = .value (.date d) ∧ Changes op first (Calendar.instant d) n) s r ⦄ := by
  unfold evaluation.change_points.outcome_boundary
  cases o with
  | Veto r =>
    simp only [spec_ok]
    exact nextOf_none fun n ⟨d, h, _⟩ => by simp [out] at h
  | Value v =>
    cases v with
    | List es =>
      simp only [spec_ok]
      exact nextOf_none fun n ⟨d, h, _⟩ => by simp [out, val] at h
    | Item i =>
      cases i with
      | Date d =>
        simp only
        refine spec_mono (comparison_boundary_spec ho first hs (hd.date d rfl)) fun r hr =>
          hr.congr fun n => ?_
        simp [out, val, item]
      | _ =>
        simp only [spec_ok]
        exact nextOf_none fun n ⟨d, h, _⟩ => by simp [out, val, item, measureVal] at h

theorem member_boundary_spec {s : math.calendar.Date} (hs : Calendar.ValidDate s) {o : Outcome}
    (hd : DatesOk o) : evaluation.change_points.member_boundary s o ⦃ r => NextOf (fun n => ∃ a b,
      out o = .value (.range (.date a) (.date b)) ∧
      (n = Calendar.instant a ∨ n = Calendar.instant b)) s r ⦄ := by
  unfold evaluation.change_points.member_boundary
  cases o with
  | Veto r =>
    simp only [spec_ok]
    exact nextOf_none fun n ⟨a, b, h, _⟩ => by simp [out] at h
  | Value v =>
    cases v with
    | List es =>
      simp only [spec_ok]
      exact nextOf_none fun n ⟨a, b, h, _⟩ => by simp [out, val] at h
    | Item i =>
      cases i with
      | Range x =>
        simp only
        unfold evaluation.change_points.range_boundary
        rcases hd.range x rfl with ⟨a, b, ha, hb, hva, hvb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
          unfold evaluation.change_points.end_boundary
          simp only
          step with sweeps_after_spec hs hva as ⟨c, hc⟩
          step with sweeps_after_spec hs hvb as ⟨d, hd'⟩
          refine spec_mono (earlier_spec hs hc hd') fun r hr => hr.congr fun n => ?_
          simp [out, val, item, ha, hb, endVal]
        · have hend : ∀ e : End, (∀ a, e ≠ .Date a) →
              evaluation.change_points.end_boundary s e ⦃ r => r = none ⦄ := by
            intro e he
            cases e <;> first | exact absurd rfl (he _) | exact (spec_ok none).mpr rfl
          step with hend _ ha as ⟨c, hc⟩
          step with hend _ hb as ⟨d, hd'⟩
          subst hc hd'
          unfold evaluation.change_points.earlier
          refine (spec_ok none).mpr (nextOf_none fun n hn => ?_)
          obtain ⟨a, b, h, -⟩ := hn
          simp only [out, val, item, Out.value.injEq, Val.range.injEq] at h
          cases hl : x.lower with
          | Date d => exact ha d hl
          | _ =>
            rw [hl] at h
            simp [endVal, measureVal] at h
      | _ =>
        simp only [spec_ok]
        exact nextOf_none fun n ⟨a, b, h, _⟩ => by simp [out, val, item, measureVal] at h

theorem readOut_at_read {entries : Slice Entry} {rs : Slice Read} {k : Nat} {r : Read} {e : Entry}
    (hr : rs.val[k]? = some r) (he : entries.val[r.entry.val]? = some e) :
    readOut entries.val rs.val k = some (out e.analysis.outcome) := by
  simp [readOut, hr, he]

/-- The next boundary of an entry whose first operand is the instant. -/
theorem first_boundary_spec {p : Program} {op : Operator} (ho : Comparison op ∨ op = .Member)
    {s : math.calendar.Date} (hs : Calendar.ValidDate s) {entries : Slice Entry}
    (he : EntriesOk p entries.val) {rs : Slice Read} (hk : 1 < rs.val.length)
    (h : ∀ r ∈ rs.val, r.entry.val < entries.val.length) :
    evaluation.change_points.first_boundary op s entries rs ⦃ r => NextOf (fun n =>
      (Comparison op ∧ ∃ d, readOut entries.val rs.val 1 = some (.value (.date d)) ∧
        Changes op true (Calendar.instant d) n) ∨
      (op = .Member ∧ ∃ x y,
        readOut entries.val rs.val 1 = some (.value (.range (.date x) (.date y))) ∧
        (n = Calendar.instant x ∨ n = Calendar.instant y))) s r ⦄ := by
  unfold evaluation.change_points.first_boundary
  have hk' : (1#usize : Usize).val < rs.val.length := by simpa using hk
  step as ⟨r, hr⟩
  have hm := h r (hr ▸ List.getElem_mem hk')
  step as ⟨e, hee⟩
  have hd := he.dates e (hee ▸ List.getElem_mem hm)
  have hout : readOut entries.val rs.val 1 = some (out e.analysis.outcome) := by
    refine readOut_at_read (r := r) ?_ ?_
    · rw [List.getElem?_eq_getElem hk, hr]
    · rw [List.getElem?_eq_getElem hm, hee]
  rw [hout]
  simp only [Option.some.injEq]
  step with is_member_spec op as ⟨b, hb⟩
  split_ifs with hc
  · have hop := hb.mp hc
    refine spec_mono (member_boundary_spec hs hd) fun r hr => hr.congr fun n => ?_
    have hno : ¬ Comparison op := fun hx => comparison_not_member hx hop
    exact ⟨fun hx => .inr ⟨hop, hx⟩, fun hx => hx.elim (fun hy => absurd hy.1 hno) (·.2)⟩
  · have hop : ¬ op = .Member := fun hx => hc (hb.mpr hx)
    have hcmp := ho.resolve_right hop
    refine spec_mono (outcome_boundary_spec hcmp true hs hd) fun r hr => hr.congr fun n => ?_
    simp [hop, hcmp]

/-- The next boundary of an entry whose second operand is the instant. -/
theorem second_boundary_spec {p : Program} {op : Operator} (ho : Comparison op)
    {s : math.calendar.Date} (hs : Calendar.ValidDate s) {entries : Slice Entry}
    (he : EntriesOk p entries.val) {rs : Slice Read} (hk : 0 < rs.val.length)
    (h : ∀ r ∈ rs.val, r.entry.val < entries.val.length) : (do
      let r ← Slice.index_usize rs 0#usize
      let e ← Slice.index_usize entries r.entry
      evaluation.change_points.outcome_boundary op false s e.analysis.outcome) ⦃ r => NextOf (fun n =>
        ∃ d, readOut entries.val rs.val 0 = some (.value (.date d)) ∧
          Changes op false (Calendar.instant d) n) s r ⦄ := by
  have hk' : (0#usize : Usize).val < rs.val.length := by simpa using hk
  step as ⟨r, hr⟩
  have hm := h r (hr ▸ List.getElem_mem hk')
  step as ⟨e, hee⟩
  have hd := he.dates e (hee ▸ List.getElem_mem hm)
  have hout : readOut entries.val rs.val 0 = some (out e.analysis.outcome) := by
    refine readOut_at_read (r := r) ?_ ?_
    · rw [List.getElem?_eq_getElem hk, hr]
    · rw [List.getElem?_eq_getElem hm, hee]
  rw [hout]
  simp only [Option.some.injEq]
  exact outcome_boundary_spec ho false hs hd

/-- The next boundary of an entry. -/
theorem entry_boundary_spec {p : Program} {s : math.calendar.Date} (hs : Calendar.ValidDate s)
    {entries : Slice Entry} (he : EntriesOk p entries.val) {ds : Slice Dependence}
    (hl : ds.val.length = entries.val.length) (i : Usize) (hi : i.val < entries.val.length) :
    evaluation.change_points.entry_boundary p s entries ds i ⦃ r =>
      NextOf (EntryBoundary p entries.val (depsOf ds) entries.val[i.val]) s r ⦄ := by
  unfold evaluation.change_points.entry_boundary
  step as ⟨e, hee⟩
  rw [← hee]
  have hget : entries.val[i.val]? = some e := by rw [List.getElem?_eq_getElem hi, hee]
  have hmem := List.mem_of_getElem? hget
  obtain ⟨node, hn⟩ := he.term e hmem
  obtain ⟨hnl, hne⟩ := List.getElem?_eq_some_iff.mp hn
  step as ⟨n', hn'⟩
  rw [hne] at hn'
  subst hn'
  have hr : Reach ds (alloc.vec.Vec.deref e.reads) := by
    intro r hm
    have := he.before i.val e hget r (by simpa using hm)
    omega
  have hreach : ∀ r ∈ (alloc.vec.Vec.deref e.reads).val, r.entry.val < entries.val.length := by
    intro r hm
    rw [← hl]
    exact hr r hm
  have hother : (∀ op es, n'.term ≠ .Primitive op es) →
      NextOf (EntryBoundary p entries.val (depsOf ds) e) s none := by
    intro hno
    refine nextOf_none fun n hb => ?_
    obtain ⟨node, op, es, h1, h2, -⟩ := hb
    rw [hn] at h1
    exact hno op es (Option.some.inj h1 ▸ h2)
  cases ht : n'.term with
  | Primitive op es =>
    simp only
    unfold evaluation.change_points.primitive_boundary
    step with is_boundary_spec op hr as ⟨b, hb⟩
    rw [deref_val] at hb
    have hlen := readDeps_length (depsOf ds) e.reads.val
    have hiff : ∀ n, EntryBoundary p entries.val (depsOf ds) e n ↔
        (Comparison op ∧ readDeps (depsOf ds) e.reads.val = [.clock, .independent] ∧ ∃ d,
          readOut entries.val e.reads.val 1 = some (.value (.date d)) ∧
          Changes op true (Calendar.instant d) n) ∨
        (Comparison op ∧ readDeps (depsOf ds) e.reads.val = [.independent, .clock] ∧ ∃ d,
          readOut entries.val e.reads.val 0 = some (.value (.date d)) ∧
          Changes op false (Calendar.instant d) n) ∨
        (op = .Member ∧ readDeps (depsOf ds) e.reads.val = [.clock, .independent] ∧ ∃ x y,
          readOut entries.val e.reads.val 1 = some (.value (.range (.date x) (.date y))) ∧
          (n = Calendar.instant x ∨ n = Calendar.instant y)) := by
      intro n
      constructor
      · rintro ⟨node, op', es', h1, h2, h3⟩
        rw [hn] at h1
        obtain rfl := Option.some.inj h1
        rw [ht] at h2
        simp only [Term.Primitive.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        exact h3
      · exact fun h => ⟨n', op, es, hn, ht, h⟩
    split_ifs with hc
    · unfold evaluation.change_points.boundary
      step with is_clock_first_spec hr as ⟨b1, hb1⟩
      rw [deref_val] at hb1
      split_ifs with h1
      · have hrs := hb1.mp h1
        have hlen2 : e.reads.val.length = 2 := by rw [← hlen, hrs]; rfl
        have hcases : Comparison op ∨ op = .Member := (hb.mp hc).imp (·.1) (·.1)
        have hfirst := first_boundary_spec hcases hs he (rs := alloc.vec.Vec.deref e.reads)
          (by simp [hlen2]) hreach
        refine spec_mono hfirst fun r hr => hr.congr fun n => ?_
        rw [hiff n, hrs]
        simp
      · have hno : ¬ readDeps (depsOf ds) e.reads.val = [.clock, .independent] :=
          fun hx => h1 (hb1.mpr hx)
        obtain ⟨hcmp, hrs⟩ : Comparison op ∧
            readDeps (depsOf ds) e.reads.val = [.independent, .clock] := by
          rcases hb.mp hc with ⟨hx, hy⟩ | ⟨-, hy⟩
          · exact ⟨hx, hy.resolve_left hno⟩
          · exact absurd hy hno
        have hlen2 : e.reads.val.length = 2 := by rw [← hlen, hrs]; rfl
        have hsecond := second_boundary_spec hcmp hs he (rs := alloc.vec.Vec.deref e.reads)
          (by simp [hlen2]) hreach
        refine spec_mono hsecond fun r hr => hr.congr fun n => ?_
        rw [hiff n, hrs]
        simp [hcmp]
    · rw [spec_ok]
      refine nextOf_none fun n hx => ?_
      rcases (hiff n).mp hx with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · exact hc (hb.mpr (.inl ⟨h1, .inl h2⟩))
      · exact hc (hb.mpr (.inl ⟨h1, .inr h2⟩))
      · exact hc (hb.mpr (.inr ⟨h1, h2⟩))
  | _ => exact (spec_ok none).mpr (hother fun op es h => by simp [ht] at h)

/-- 10.4: the boundary that is next after an instant, in its offset. -/
theorem next_boundary_spec {p : Program} {s : math.calendar.Date} (hs : Calendar.ValidDate s)
    {entries : Slice Entry} (he : EntriesOk p entries.val) {ds : Slice Dependence}
    (hl : ds.val.length = entries.val.length) : evaluation.change_points.next_boundary p s entries ds
      ⦃ r => IsNext p entries.val (depsOf ds) s r ⦄ := by
  unfold evaluation.change_points.next_boundary evaluation.change_points.next_boundary_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option math.calendar.Date × Usize) => entries.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ entries.val.length ∧ NextOf (fun n => ∃ (j : Nat) (e : Entry),
      j < q.2.val ∧ entries.val[j]? = some e ∧
      EntryBoundary p entries.val (depsOf ds) e n) s q.1)
  · rintro ⟨next, i⟩ ⟨hi, h⟩
    unfold evaluation.change_points.next_boundary_loop.body
    simp only at hi h ⊢
    split_ifs with hc
    · have hi' : i.val < entries.val.length := by scalar_tac
      step with entry_boundary_spec hs he hl i hi' as ⟨o, ho⟩
      step with earlier_spec hs h ho as ⟨next', hn'⟩
      step as ⟨i', hi''⟩
      rw [hi'']
      refine ⟨by scalar_tac, hn'.congr fun n => ?_, by scalar_tac⟩
      constructor
      · rintro (⟨j, e, hj, hje, hb⟩ | hb)
        · exact ⟨j, e, by omega, hje, hb⟩
        · exact ⟨i.val, _, by omega, List.getElem?_eq_getElem hi', hb⟩
      · rintro ⟨j, e, hj, hje, hb⟩
        rcases Nat.lt_or_ge j i.val with hlt | hge
        · exact .inl ⟨j, e, hlt, hje, hb⟩
        · have hji : j = i.val := by omega
          subst hji
          rw [List.getElem?_eq_getElem hi'] at hje
          exact .inr (Option.some.inj hje ▸ hb)
    · rw [spec_ok]
      have hlen : i.val = entries.val.length := by scalar_tac
      refine nextOf_iff.mp (h.congr fun n => ?_)
      constructor
      · rintro ⟨j, e, -, hje, hb⟩
        exact ⟨e, List.mem_of_getElem? hje, hb⟩
      · rintro ⟨e, hm, hb⟩
        obtain ⟨j, hj, hje⟩ := mem_iff_index.mp hm
        exact ⟨j, e, by omega, hje, hb⟩
  · exact ⟨by simp, nextOf_none fun n ⟨j, e, hj, _⟩ => by simp at hj⟩

end Lemma.Proofs
