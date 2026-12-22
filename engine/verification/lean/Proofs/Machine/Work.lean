module
public import Proofs.Machine.Run

/-! The work of a call that makes an answer, as a number of the request and the answer
(`machineWork`): the cells of the request and of the root places, the cells of the entries at the
cost of the largest of them, and the rows and the reads that one step goes through. The charges of
the run (`RunRates`) are those of the largest entry of the answer. -/

@[expose] public section

namespace Lemma.Machine

open Aeneas Aeneas.Std Lemma.Link Lemma.Ir Classical

/-- The largest number of a list. -/
def maxOf (xs : List Nat) : Nat := xs.foldr max 0

theorem le_maxOf {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ maxOf xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [maxOf, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem le_maxOf_map {α : Type} {f : α → Nat} {xs : List α} {x : α} (h : x ∈ xs) :
    f x ≤ maxOf (xs.map f) :=
  le_maxOf (List.mem_map_of_mem h)

/-- The cells of a step that needs a place, for the largest entry of an answer. -/
noncomputable def pushRate (c : Ctx) (E : List Entry) : Nat :=
  18 + maxOf (E.map fun e => suppliedCost c e.place + shapeCost e.place)

/-- The cells of a finished entry, for the largest entry of an answer. -/
noncomputable def entryRate (c : Ctx) (E : List Entry) : Nat :=
  pushRate c E + 18 + 4 * maxOf (E.map fun e => max e.reads.length e.outcome.listLen) +
    maxOf (E.map fun e => shapeCost e.place)

/-- The charges of a run against an answer. -/
noncomputable def ratesOf (c : Ctx) (E : List Entry) : RunRates :=
  ⟨entryRate c E, pushRate c E, supSum c E⟩

theorem ratesOf_valid {c : Ctx} {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E) :
    (ratesOf c E).Valid c E := by
  refine ⟨?_, ?_, le_rfl⟩
  · intro e he
    have := le_maxOf_map (f := fun e : Entry => suppliedCost c e.place + shapeCost e.place) he
    simp only [ratesOf, pushRate]
    omega
  · intro es hes hsub e he
    obtain ⟨e', he', hp⟩ := hsub e he
    obtain ⟨ho, hr⟩ := hdet es E hes hE e he e' he' hp.symm
    have h1 := le_maxOf_map (f := fun e : Entry => max e.reads.length e.outcome.listLen) he'
    have h2 := le_maxOf_map (f := fun e : Entry => shapeCost e.place) he'
    have h3 : e.reads.dedup.length ≤ e.reads.length := (List.dedup_sublist _).length_le
    rw [hr, ho] at *
    rw [hp] at h2
    simp only [ratesOf, entryRate]
    omega

/-- The members of the root definition. -/
def rootMembers (c : Ctx) : Nat :=
  ((c.prog.definitions[c.prog.root]?).map fun D => D.members.length).getD 0

/-- The work of a call that makes the answer `E` for a request: the work of the request
(`Ctx.requestWork`), the cells of the request, of its
paths and of the root places, the cells of the entries and of the places they wait for, the cells
of the supplied values, the places that the values of the entries give (a queue of at most the
entries for each entry), the cells of the entries and of the supplied values once more for an
explanation, which steps the rules of the entries again, and the rows and the reads of the largest
step. -/
noncomputable def answerWork (c : Ctx) (E : List Entry) : Nat :=
  c.requestWork + c.requestCost + 4 * c.requestPaths + 2 * rootMembers c + 1 +
    (entryRate c E + pushRate c E) * E.length + supSum c E +
    (entryRate c E * E.length + supSum c E) +
    2 * (E.length * E.length) + 8 * E.length +
    maxOf (E.map fun e => e.outcome.listLen * (c.prog.maxKey + 1)) +
    maxOf (E.map fun e => e.reads.length + suppliedCost c e.place)

/-- Preparation and evaluation can reuse the same indices. Only the work of
the answer bounds the heap inherited by a subsequent graph traversal. -/
noncomputable def machineWork (c : Ctx) (E : List Entry) : Nat :=
  max (planWork c.prog c.ann) (answerWork c E)

/-- The work of a request is part of the work of every call for it. -/
theorem requestWork_le (c : Ctx) (E : List Entry) : c.requestWork ≤ machineWork c E := by
  unfold machineWork answerWork
  omega

theorem WorkFor.mono {c : Ctx} {E : List Entry} {W W' : Nat} (h : WorkFor c E W) (le : W ≤ W') :
    WorkFor c E W' :=
  ⟨h.len.trans le, fun e he => (h.rows e he).trans le, fun e he => (h.reads e he).trans le,
    h.requestIndex.trans le, h.program.trans le⟩

/-- The runtime can intern paths before it knows which keys a request
uses. Only the cells beyond the initial allowance consume extra work. -/
noncomputable def workFromCells (c : Ctx) (E : List Entry) (cells : Nat) : Nat :=
  machineWork c E + (cells - (c.requestCost + c.requestPaths))

theorem workFromCells_initial {c : Ctx} {heap : eval.heap.Heap} (E : List Entry)
    (init : InitialHeap c heap) :
    workFromCells c E heap.cells.val.length = machineWork c E := by
  simp [workFromCells, Nat.sub_eq_zero_of_le init.1]

theorem machineWork_for (c : Ctx) (E : List Entry) : WorkFor c E (machineWork c E) := by
  refine ⟨?_, ?_, ?_, ?_, le_max_left _ _⟩
  · have h : 1 ≤ pushRate c E := by unfold pushRate; omega
    have := Nat.mul_le_mul_right E.length (h.trans (Nat.le_add_left _ (entryRate c E)))
    unfold machineWork answerWork
    omega
  · intro e he
    have := le_maxOf_map (f := fun e : Entry => e.outcome.listLen * (c.prog.maxKey + 1)) he
    unfold machineWork answerWork
    omega
  · intro e he
    have := le_maxOf_map (f := fun e : Entry => e.reads.length + suppliedCost c e.place) he
    unfold machineWork answerWork
    omega

  · exact (Nat.le_add_left _ _).trans (requestWork_le c E)

/-- The cells that a run from the root places may hold are within the work. -/
theorem machineWork_budget (c : Ctx) (E : List Entry) {cells : Nat}
    (h : cells ≤ c.requestCost + c.requestPaths + rootMembers c + 1) :
    cells + c.requestPaths + (ratesOf c E).entry * E.length + (ratesOf c E).push * E.length +
      (ratesOf c E).supplied ≤ machineWork c E := by
  simp only [ratesOf, machineWork, answerWork, Nat.add_mul]
  omega

/-- Extra cells precede the root instance. They survive the run, but
are charged once, independently of the number of frame or entry writes. -/
theorem workFromCells_budget (c : Ctx) (E : List Entry) {start cells : Nat}
    (h : cells ≤ start + rootMembers c + 1) :
    cells + c.requestPaths + (ratesOf c E).entry * E.length + (ratesOf c E).push * E.length +
      (ratesOf c E).supplied ≤ workFromCells c E start := by
  have := machineWork_budget c E (cells := c.requestCost + c.requestPaths + rootMembers c + 1)
    (Nat.le_refl _)
  unfold workFromCells
  omega

/-- The cells and the queue of a run with the sweep are within the work. -/
theorem machineWork_sweep (c : Ctx) (E : List Entry) {cells roots : Nat}
    (h : cells ≤ c.requestCost + c.requestPaths + rootMembers c + 1) (hr : roots ≤ rootMembers c) :
    cells + 2 * c.requestPaths + (ratesOf c E).entry * E.length + (ratesOf c E).supplied +
      (ratesOf c E).push * E.length + E.length + E.length * E.length + roots ≤
        machineWork c E := by
  simp only [ratesOf, machineWork, answerWork, Nat.add_mul]
  omega

/-- The cells of an explanation after `total` are within the work. -/
theorem machineWork_explain (c : Ctx) (E : List Entry) {cells : Nat}
    (h : cells ≤ c.requestCost + 3 * c.requestPaths + rootMembers c + 1 +
      entryRate c E * E.length + supSum c E + 3 * E.length + 2 * (E.length * E.length)) :
    cells + c.requestPaths + (entryRate c E * E.length + supSum c E) ≤ machineWork c E := by
  simp only [machineWork, answerWork, Nat.add_mul]
  omega

/-- A stop for the work of the machine is a stop of the contract. -/
theorem stopFor_of_stopped {W : Nat} {s : eval.storage.Stop} (h : Stopped W s) : StopFor W s := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  have hb : Usize.max + 1 = 2 ^ Usize.numBits := by
    simp [Usize.max, Usize.numBits]
  omega

end Lemma.Machine
