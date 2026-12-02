module
public import Proofs.Machine.RunAll
public import Proofs.Machine.Roots
public import Proofs.Machine.Cost
public import Proofs.Machine.TypedFacts
public import Proofs.Machine.PlaceCost
public import Proofs.Machine.ScanSpec
public import Proofs.Steps.ListsSrcFun
public import Proofs.RankFinal

/-! Package M (the machine): what `eval`, `sweep` and `explain` start from, and the facts about the
answer of reference that all three use. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- On a 64-bit platform, which a representable program says it is. -/
theorem usizeMax_of {c : Ctx} (hc : c.Representable) : Usize.max = 2 ^ 64 - 1 := by
  have h64 : System.Platform.numBits = 64 := hc.1.1
  have hb : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp [Usize.max, UScalarTy.numBits, Usize.numBits]
  rw [hb, h64]

/-- A memo stands for one list of entries. -/
theorem memoRep_fun {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {m : eval.outcome.Memo} {es es' : List Entry} (h : MemoRep nodes cs m es)
    (h' : MemoRep nodes cs m es') : es = es' := by
  refine forall₂_fun (R := EntryRep nodes cs) (fun e x y hx hy => ?_) h h'
  obtain ⟨hp, ho, hr⟩ := hx
  obtain ⟨hp', ho', hr'⟩ := hy
  cases x; cases y
  simp only [Entry.mk.injEq]
  exact ⟨placeFun hp hp', outcomeFun ho ho', placesFun hr hr'⟩

/-- The answer of reference of the machine for a planned program and an accepted request, and what the
rules of the machine need to know of it. -/
theorem reference {c : Ctx} {L : Limits} (hdet : Determinism c) (hP : PairsBound)
    (hR : c.Representable) (hS : Setup c c.ann L) :
    ∃ E : List Entry, SweepLaw c (c.prog.bound c.ann L.rows) E ∧ E.length ≤ 2 ^ 30 ∧
      (∀ e ∈ E, e.outcome.DimBounded) ∧ NumsFit E ∧ CostOk c E ∧ PairsOk c E ∧
      PlacesInProgram c E ∧ PlaceCostOk c E := by
  obtain ⟨E, hE⟩ := answerExists_final c c.ann L hS
  have hlim := hS.planned.hlimit
  have hlen : E.length ≤ 2 ^ 30 := by
    have := hE.2.2.1
    unfold longest at hlim
    omega
  exact ⟨E, hE, hlen, dimBounded_answer hS hE.1 hE.2.2.2,
    numsFit_answer hS hE.1 hE.2.2.2, costOkDistinct hS hdet hE.1 hE.2.2.2, hP c L hS E hE.1 hE.2.2.2,
    placesInProgram_answer hS hE.1 hE.2.2.2, placeCostBound_proof c L hR hS E hE.1 hE.2.2.2⟩

/-- A place that a place reads, directly or not, in an answer in which every entry other than the one
for the place is read by a later one. -/
theorem reached_of_readLater {es : List Entry} {π : Place}
    (h : ∀ i e, es[i]? = some e → e.place = π ∨ ReadLater es i) :
    ∀ e ∈ es, Reached es π e.place := by
  have key : ∀ n i e, es.length - i = n → es[i]? = some e → Reached es π e.place := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i e hn hi
      rcases h i e hi with hp | ⟨j, e1, e2, hij, hi1, hj, hmem⟩
      · rw [hp]; exact Reached.here
      · have hlt : j < es.length := (List.getElem?_eq_some_iff.mp hj).1
        have hr := ih (es.length - j) (by omega) j e2 rfl hj
        rw [hi] at hi1
        cases hi1
        exact Reached.read hr (List.mem_map.mpr ⟨e2, List.mem_of_getElem? hj, rfl⟩) hmem
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact key _ i e rfl hi

end Lemma.Machine
