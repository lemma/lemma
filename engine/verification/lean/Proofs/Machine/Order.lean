module
public import Proofs.Machine.PrefixStep
public import Proofs.Explains
public import Proofs.AnswerExtend
public import Proofs.TypeSound.Main4
public import Proofs.ProvenanceTheorem
public import Proofs.Machine.CostList

/-! Package M (the machine): the facts about answers that the stack machine rests on.

A reference answer `E` (the answer that theorem 2 gives) holds every place that the machine makes an
entry for. A place that the rule needs is read by the rule in `E`, so it is earlier than the place in
`E`, and it is read by the rule whenever the machine has finished it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## The memo of the entries -/

theorem ofEntries_le_append (es new : List Entry) :
    Memo.Le (Memo.ofEntries es) (Memo.ofEntries (es ++ new)) := by
  intro x v hx
  unfold Memo.ofEntries at hx ⊢
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [List.find?_append, ha]
  rfl

theorem ofEntries_none {es : List Entry} (hn : (es.map (·.place)).Nodup) {x : Place}
    (h : Memo.ofEntries es x = none) : ∀ e ∈ es, e.place ≠ x := by
  intro e he hx
  have := Memo.ofEntries_of_mem hn he
  rw [hx, h] at this
  exact absurd this (by simp)

theorem ofEntries_none_of {es : List Entry} {x : Place} (h : ∀ e ∈ es, e.place ≠ x) :
    Memo.ofEntries es x = none := by
  unfold Memo.ofEntries
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he
  simpa using h e he

/-- The memo of an answer that has only places of the reference answer is below the memo of it. -/
theorem ofEntries_le_ref {c : Ctx} (hdet : Determinism c) {es E : List Entry} (hes : IsAnswer c es)
    (hE : IsAnswer c E) (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) :
    Memo.Le (Memo.ofEntries es) (Memo.ofEntries E) := by
  intro x v hx
  obtain ⟨e, he, rfl, rfl⟩ := ofEntries_exists hx
  obtain ⟨e', he', hp⟩ := hsub e he
  have := Memo.ofEntries_of_mem hE.1 he'
  rw [hp] at this
  rw [this, (hdet es E hes hE e he e' he' hp.symm).1]

/-- What the rule of an entry reads is an earlier entry. -/
theorem read_earlier {c : Ctx} {E : List Entry} (hE : IsAnswer c E) {i : Nat} {e : Entry}
    (hi : E[i]? = some e) {r : Place} (hr : r ∈ e.reads) :
    ∃ j e', j < i ∧ E[j]? = some e' ∧ e'.place = r := by
  obtain ⟨x, hx⟩ := Step.defd (hE.2 i e hi) r hr
  obtain ⟨k, a, hk, hka, hap, -⟩ := Memo.ofEntries_take hx
  exact ⟨k, a, hk, hka, hap⟩

/-! ## Places that the rule needs -/

/-- Every rule of the place from a memo that has what `M` has reads `q`. -/
def Forced (c : Ctx) (M : Memo) (π q : Place) : Prop :=
  ∀ M2, M.Le M2 → ∀ rs o, Step c M2 π rs o → q ∈ rs

theorem Forced.mono {c : Ctx} {M M' : Memo} {π q : Place} (h : Forced c M π q) (hle : M.Le M') :
    Forced c M' π q :=
  fun M2 hM2 => h M2 (fun x v hx => hM2 x v (hle x v hx))

/-- The place that the first read missing in the memo names is read by every rule from a memo that
has what the memo has. -/
theorem forced_of_need {c : Ctx} {M : Memo} {π q : Place}
    (h : ∃ (M' : Memo) (rs : List Place) (o : Outcome), M.Le M' ∧ Step c M' π rs o ∧
      ∃ pre post, rs = pre ++ q :: post ∧ ∀ r ∈ pre, M r ≠ none) : Forced c M π q := by
  intro M2 hle rs2 o2 h2
  obtain ⟨M', rs, o, hle', hs, pre, post, rfl, hpre⟩ := h
  refine Step.read_forced hs h2 ?_
  intro r hr
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hpre r hr)
  rw [hle' r v hv, hle r v hv]

/-! ## The state of the machine -/

theorem places_ne {E : List Entry} (hn : (E.map (·.place)).Nodup) {i j : Nat} {e1 e2 : Entry}
    (h1 : E[i]? = some e1) (h2 : E[j]? = some e2) (hij : i ≠ j) : e1.place ≠ e2.place := by
  intro hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h2
  have := List.nodup_iff_injective_get.mp hn
  have := @this ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using hp)
  exact hij (by simpa using this)

/-- The places on the stack with their positions in the reference answer, the top first. -/
def OnRef (E : List Entry) : List Place → List Nat → Prop :=
  List.Forall₂ fun a i => ∃ e, E[i]? = some e ∧ e.place = a

/-- A number written in a place of an answer is within the limit of exact arithmetic (`Fits`): the places
of an answer are typed, and `Typed.number` requires it. -/
def NumsFit (E : List Entry) : Prop := ∀ e ∈ E, ∀ q, e.place.expr = .number q → Fits q

/-- The state of the machine, as the Lean says it, when it is run from the place `π0` after the
entries `es0`: the entries `es` are an answer with places of the reference answer `E`; the stack
`ps` (the top first) holds places of `E` without an entry, in strictly increasing positions of `E`,
each needed by the place below it; every new entry is the root, read by a later entry, or needed by
a place on the stack; the root is the bottom of the stack, or the stack is empty and the root has its entry. -/
structure Abs (c : Ctx) (E es0 es : List Entry) (π0 : Place) (ps : List Place) (is : List Nat) :
    Prop where
  ans : IsAnswer c es
  sub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place
  ext : ∃ new, es = es0 ++ new
  onref : OnRef E ps is
  inc : is.Pairwise (· < ·)
  nostack : ∀ a ∈ ps, Memo.ofEntries es a = none
  chain : List.IsChain (fun a b => Forced c (Memo.ofEntries es) b a) ps
  claimed : ∀ i e, es[i]? = some e → es0.length ≤ i →
    e.place = π0 ∨ ReadLater es i ∨ ∃ a ∈ ps, Forced c (Memo.ofEntries es) a e.place
  root : (ps ≠ [] ∧ ps.getLast? = some π0) ∨ (ps = [] ∧ HasEntry es π0)

theorem OnRef.lt {E : List Entry} {ps : List Place} {is : List Nat} (h : OnRef E ps is) :
    ∀ i ∈ is, i < E.length := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨e, he, -⟩ := hab
      exact (List.getElem?_eq_some_iff.mp he).1
    · exact ih i hi

theorem OnRef.length_le {E : List Entry} {ps : List Place} {is : List Nat} (h : OnRef E ps is)
    (hinc : is.Pairwise (· < ·)) : ps.length ≤ E.length := by
  have hlen : ps.length = is.length := List.Forall₂.length_eq h
  have hnd : is.Nodup := hinc.imp (fun h => Nat.ne_of_lt h)
  have hsub : is.toFinset ⊆ Finset.range E.length :=
    fun i hi => Finset.mem_range.mpr (h.lt i (by simpa using hi))
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this
  simpa [hlen] using this

end Lemma.Ir
