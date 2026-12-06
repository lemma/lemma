module
public import Proofs.PlacedLaw
public import Specification.Link.Answering

/-! Every place that has an entry in an answer for the swept places has one in an answer for every
place of the request (`SweepInTotal`): a swept place is a place of the request, and so is every place
that one reads, by the outcomes and the reads that every answer gives a place (`Determinism`). -/

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {es T : List Entry} {n : Nat}

/-- A place of the request has, in an answer for every place of the request, the outcome that another
answer gives it. -/
theorem total_agree (hdet : Determinism c) (hA : IsAnswer c es) (hL : TotalLaw c n T) {π : Place}
    {o : Outcome} (hp : Placed c (Memo.ofEntries T) π) (ho : Memo.ofEntries es π = some o) :
    Memo.ofEntries T π = some o := by
  obtain ⟨e', he', hp'⟩ := hL.2.1 π hp
  obtain ⟨e, he, hep, heo⟩ : ∃ e ∈ es, e.place = π ∧ e.outcome = o := by
    unfold Memo.ofEntries at ho
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ho
    exact ⟨a, List.mem_of_find?_eq_some ha, by simpa using List.find?_some ha, rfl⟩
  have hagree := (hdet es T hA hL.1 e he e' he' (hep.trans hp'.symm)).1
  rw [← hp', Memo.ofEntries_of_mem hL.1.1 he', ← hagree, heo]

mutual

/-- A swept place of an answer is a place of the request of an answer for every place of the
request. -/
theorem Swept.placed_total (hdet : Determinism c) (hA : IsAnswer c es) (hL : TotalLaw c n T)
    {π : Place} (h : Swept c (Memo.ofEntries es) π) : Placed c (Memo.ofEntries T) π :=
  match π, h with
  | _, .root hr => .root hr
  | _, .list hπ hv ht he =>
    have h1 := Swept.placed_total hdet hA hL hπ
    .list h1 (total_agree hdet hA hL h1 hv) ht he
  | _, .inst _ hv hj hD hm => .inst (SweptValue.placed_total hdet hA hL hv) hj hD hm

theorem SweptValue.placed_total (hdet : Determinism c) (hA : IsAnswer c es) (hL : TotalLaw c n T)
    {v : Value} (h : SweptValue c (Memo.ofEntries es) v) : PlacedValue c (Memo.ofEntries T) v :=
  match v, h with
  | _, .place hπ hv =>
    have h1 := Swept.placed_total hdet hA hL hπ
    .place h1 (total_agree hdet hA hL h1 hv)
  | _, .ready h ht hr => .ready (SweptValue.placed_total hdet hA hL h) ht hr
  | _, .row h hr => .row (SweptValue.placed_total hdet hA hL h) hr

end

/-- Every entry of an answer for the swept places is for a place of the request of an answer for
every place of the request. -/
theorem sweep_placed_total (hdet : Determinism c) {m : Nat} (hS : SweepLaw c m es)
    (hL : TotalLaw c n T) : ∀ e ∈ es, Placed c (Memo.ofEntries T) e.place := by
  have key : ∀ k i e, es.length - i ≤ k → es[i]? = some e →
      Placed c (Memo.ofEntries T) e.place := by
    intro k
    induction k with
    | zero =>
      intro i e hk he
      have := (List.getElem?_eq_some_iff.mp he).1
      omega
    | succ k ih =>
      intro i e hk he
      rcases hS.2.2.2 i e he with hp | ⟨j, e1, e2, hij, h1, h2, hr⟩
      · exact hp.placed_total hdet hS.1 hL
      · have h1' : e1 = e := by rw [he] at h1; exact (Option.some.inj h1).symm
        subst h1'
        have hf2 := ih j e2 (by
          have := (List.getElem?_eq_some_iff.mp h2).1
          omega) h2
        obtain ⟨e2', he2', hp2'⟩ := hL.2.1 _ hf2
        obtain ⟨i2, hi2⟩ := List.mem_iff_getElem?.mp he2'
        have hreads := (hdet es T hS.1 hL.1 e2 (List.mem_of_getElem? h2) e2' he2' hp2'.symm).2
        have hstep := step_full hL.1 hi2
        rw [hp2'] at hstep
        exact .read hf2 (.read hstep (hreads ▸ hr))
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact key es.length i _ (by omega) (List.getElem?_eq_getElem hi)

end Lemma.Ir

namespace Lemma.Link

open Lemma.Ir

/-- Every place that has an entry in an answer for the swept places has one in an answer for every
place of the request. -/
theorem sweepInTotal : SweepInTotal := by
  intro c A L es T _ hSw hT π ⟨e, he, hp⟩
  exact hp ▸ hT.2.1 _ (sweep_placed_total (determinism c) hSw hT e he)

end Lemma.Link
