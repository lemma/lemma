import LemmaVerified.Analyses

/-! The table of entries (`core/src/tables.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs tables Rules

/-- A place has an entry. -/
def Has (entries : List Entry) (p : Place) : Prop := ∃ e ∈ entries, e.place = p

/-- Analyses that agree with the entries. -/
def Agree (entries : List Entry) (α : Analyses) : Prop :=
  ∀ e ∈ entries, α e.place = reading e.analysis

/-- The reads are these places, with this demand. -/
def Reads (entries : List Entry) (reads : List Read) (places : List (Place × Bool)) : Prop :=
  readPlaces entries reads = places.map (fun r => (some r.1, r.2))

/-- What an entry is under any analyses that agree with the entries. -/
def Ruled (request : Request) (entries : List Entry) (φ : Usize) (a : Reading)
    (reads : List Read) (t : Term) : Prop :=
  ∃ places, Reads entries reads places ∧
    ∀ α, Agree entries α → Rule request α φ a places t

/-- A value of a type (7.13). Its numbers are within the limit. -/
inductive ValueIs : Value → Ty → Prop
  | boolean {b} : ValueIs (.Boolean b) .Boolean
  | number {r} : Exact r → ValueIs (.Number r) .Number
  | ratio {r} : Exact r → ValueIs (.Ratio r) .Ratio

/-- An outcome of a type (7.13): a value of the type, or any veto. -/
def OutcomeIs (o : Outcome) (T : Ty) : Prop := ∀ v, o = .Value v → ValueIs v T

/-- The outcome has the type of the term. -/
def WellTyped (p : Program) (e : Usize) (o : Outcome) : Prop :=
  ∀ T, HasType p e T → OutcomeIs o T

/-- The invariant of the table. -/
structure TableOk (p : Program) (request : Request) (U : Universe) (entries : List Entry)
    (slots : List (Option Usize)) : Prop where
  length : slots.length = p.terms.val.length
  frame : ∀ e ∈ entries, e.place.frame = 0#usize
  scope : ∀ e ∈ entries, e.place.term.val < p.terms.val.length
  slot : ∀ (i : Nat) (e : Entry), entries[i]? = some e →
    ∃ u : Usize, u.val = i ∧ slots[e.place.term.val]? = some (some u)
  entry : ∀ (n : Nat) (u : Usize), slots[n]? = some (some u) →
    ∃ e, entries[u.val]? = some e ∧ e.place.term.val = n
  wf : ∀ e ∈ entries, Wf U e.analysis
  typed : ∀ e ∈ entries, WellTyped p e.place.term e.analysis.outcome
  before : ∀ (i : Nat) (e : Entry), entries[i]? = some e → ∀ r ∈ e.reads.val, r.entry.val < i
  ruled : ∀ e ∈ entries, ∃ t, p.terms.val[e.place.term.val]? = some t ∧
    Ruled request entries e.place.frame (reading e.analysis) e.reads.val t

theorem Agree.extend {es : List Entry} {e : Entry} {α : Analyses} (h : Agree (es ++ [e]) α) :
    Agree es α := fun x hx => h x (List.mem_append_left _ hx)

theorem readPlaces_extend {es : List Entry} (e : Entry) {rs : List Read}
    (h : ∀ r ∈ rs, r.entry.val < es.length) :
    readPlaces (es ++ [e]) rs = readPlaces es rs := by
  apply List.map_congr_left
  intro r hr
  rw [List.getElem?_append_left (h r hr)]

theorem Reads.scope {es : List Entry} {rs : List Read} {ps : List (Place × Bool)}
    (h : Reads es rs ps) : ∀ r ∈ rs, r.entry.val < es.length := by
  intro r hr
  have hm : ((es[r.entry.val]?).map (·.place), r.demanded) ∈ readPlaces es rs :=
    List.mem_map_of_mem hr
  rw [h, List.mem_map] at hm
  obtain ⟨x, -, hx⟩ := hm
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at hx
  simp at hx

theorem Reads.extend {es : List Entry} (e : Entry) {rs : List Read} {ps : List (Place × Bool)}
    (h : Reads es rs ps) : Reads (es ++ [e]) rs ps := by
  unfold Reads
  rw [readPlaces_extend e h.scope]
  exact h

theorem Ruled.extend {request : Request} {es : List Entry} (e : Entry) {φ a rs t}
    (h : Ruled request es φ a rs t) : Ruled request (es ++ [e]) φ a rs t := by
  obtain ⟨ps, hr, hα⟩ := h
  exact ⟨ps, hr.extend e, fun α ha => hα α ha.extend⟩

theorem Reads.nil (es : List Entry) : Reads es [] [] := rfl

theorem Reads.push {es : List Entry} {rs : List Read} {ps : List (Place × Bool)}
    (h : Reads es rs ps) {u : Usize} {e : Entry} (he : es[u.val]? = some e) (b : Bool) :
    Reads es (rs ++ [⟨u, b⟩]) (ps ++ [(e.place, b)]) := by
  unfold Reads readPlaces at *
  rw [List.map_append, List.map_append, h]
  simp [he]

variable {p : Program} {request : Request} {U : Universe} {t : Table}

abbrev TableIs (p : Program) (request : Request) (U : Universe) (t : tables.Table) : Prop :=
  TableOk p request U t.entries.val t.slots.val

theorem TableOk.unique {es : List Entry} {sl : List (Option Usize)} (h : TableOk p request U es sl)
    {i j : Nat} {e e' : Entry} (hi : es[i]? = some e) (hj : es[j]? = some e')
    (hp : e.place = e'.place) : i = j := by
  obtain ⟨u, rfl, hu⟩ := h.slot i e hi
  obtain ⟨v, rfl, hv⟩ := h.slot j e' hj
  rw [hp, hv] at hu
  simp at hu
  rw [hu]

/-- The analysis of an entry is what any agreeing analyses give its place. -/
theorem Agree.at {es : List Entry} {α : Analyses} (h : Agree es α) {i : Nat} {e : Entry}
    (he : es[i]? = some e) : α e.place = readingAt es i := by
  rw [h e (List.mem_of_getElem? he), readingAt, he]

theorem TableOk.agree {es : List Entry} {sl : List (Option Usize)}
    (h : TableOk p request U es sl) : Agree es (analysisAt es) := by
  intro e he
  unfold analysisAt
  cases hf : es.find? (fun x => x.place = e.place) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf e he)
  | some e' =>
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
    have := h.unique (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hp.symm
    subst this
    rfl

/-- What `find` gives. -/
theorem find_spec (h : TableIs p request U t) (pl : Place) (hf : pl.frame = 0#usize)
    (hs : pl.term.val < p.terms.val.length) :
    tables.find t pl ⦃ r =>
      match r with
      | none => t.slots.val[pl.term.val]? = some none
      | some u => ∃ e, t.entries.val[u.val]? = some e ∧ e.place = pl ⦄ := by
  unfold tables.find
  have hl := h.length
  step as ⟨o, ho⟩
  have ho' : t.slots.val[pl.term.val]? = some o := by
    rw [List.getElem?_eq_getElem (by omega), ho]
  cases o with
  | none => simpa using ho'
  | some u =>
    simp only
    obtain ⟨e, he, hn⟩ := h.entry _ _ ho'
    refine ⟨e, he, ?_⟩
    have h1 := h.frame e (List.mem_of_getElem? he)
    obtain ⟨⟨f, n⟩, a, rs⟩ := e
    obtain ⟨f', n'⟩ := pl
    simp only at *
    subst h1 hf
    have : n = n' := by scalar_tac
    rw [this]

@[step]
theorem with_read_spec (rs : alloc.vec.Vec Read) (u : Usize) (b : Bool)
    (h : rs.length < Usize.max) :
    tables.with_read rs u b ⦃ r => r.val = rs.val ++ [⟨u, b⟩] ⦄ := by
  unfold tables.with_read
  step*

/-- Reading the analysis of an entry. -/
theorem entry_index {u : Usize} {e : Entry} (h : t.entries.val[u.val]? = some e) :
    ∃ hl : u.val < t.entries.val.length, t.entries.val[u.val] = e := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨hl, he⟩

end Lemma.Proofs
