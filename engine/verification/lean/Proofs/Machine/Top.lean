module
public import Proofs.Machine.Roots
public import Proofs.Machine.TypedFacts
public import Proofs.Machine.Work
public import Proofs.Steps.ListsSrcFun

/-! What `eval`, `sweep`, `total` and `explain` start from, and facts about memos and answers
that all of them use. -/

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

/-- A memo stands for one list of entries: the places and the outcomes are those of the memo, and
the reads of an entry are those that its rule gives on the entries before it (`Step.det`). -/
theorem memoRep_fun {c : Ctx} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {m : eval.outcome.Memo} {es es' : List Entry} (h : MemoRep c nodes heap m es)
    (h' : MemoRep c nodes heap m es') : es = es' := by
  have hl : es.length = es'.length := by
    rw [← List.Forall₂.length_eq h.1, List.Forall₂.length_eq h'.1]
  have key : ∀ n, es.take n = es'.take n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.take_add_one, List.take_add_one, ih]
      congr 1
      cases ha : es[n]? with
      | none =>
        have : es'.length ≤ n := by
          have := List.getElem?_eq_none_iff.mp ha; omega
        rw [List.getElem?_eq_none_iff.mpr this]
      | some a =>
        obtain ⟨x, hx, hxa⟩ := Lemma.Link.forall₂_getElem?' h.1 ha
        obtain ⟨b, hb, hxb⟩ := Lemma.Ir.forall₂_getElem? h'.1 hx
        rw [hb]
        have hp : a.place = b.place := placeFun hxa.1 hxb.1
        have ho : a.outcome = b.outcome := outcomeFun hxa.2 hxb.2
        have s1 := h.2.1 n a ha
        have s2 := h'.2.1 n b hb
        rw [ih, hp] at s1
        have hr := (Step.det (fun _ _ _ x y => by rw [x] at y; cases y; rfl) s1 s2).1
        obtain ⟨ap, ao, ar⟩ := a
        obtain ⟨bp, bo, br⟩ := b
        simp only at hp ho hr
        subst hp ho hr
        rfl
  rw [← List.take_length (l := es), ← List.take_length (l := es'), key, hl]

end Lemma.Machine
