module
public import Proofs.BoundAssemble4
public import Proofs.BoundInstancesAnswer

/-! The length bound of the answer (`Program.bound`): an answer in which every entry is swept or read by
a later one has no more entries than the bound of the program. The pieces are the cover (every entry
is a place of the nodes or of a size), the instances, the totals and the counting. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

theorem sited_answer (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i) :
    ∀ d, ∀ i ∈ answerInstances es d, ∀ l, c.req (i.path ++ [.label l]) ≠ none →
      c.evidence.site i.path = some d := by
  intro d i hi l hne
  obtain ⟨hid, e, he, rfl⟩ := mem_answerInstances.mp hi
  obtain ⟨p, l', d', D', m', hk, hsite, -⟩ := hS.intake.1 _ hne
  obtain ⟨hp, -⟩ := List.append_inj' hk (by simp)
  subst hp
  have := framesSited' hS hA hall e he d' hsite
  rw [← hid, ← this]
  exact hsite

/-- What an answer gives of the pieces of the totals, but for the number of instances. -/
theorem tot_answer (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i) :
    Tot c A L es (answerInstances es) where
  setup := hS
  answer := hA
  defn := fun _ _ hi => (mem_answerInstances.mp hi).1
  paths := paths_answer hS hA hall
  sited := sited_answer hS hA hall
  args := fun d l => args_answer hS (answer_made hS hA hall) (answer_cover hS hA hall) d l
  within := within_answer hA hall hS

theorem count_answer (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i) :
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (answerInstances es d).card ≤ c.prog.framesOf A L.rows d := by
  have T := tot_answer hS hA hall
  have hR := answer_made hS hA hall
  have hX := answer_cover hS hA hall
  have hacc := hS.planned.haccepted
  have key : ∀ m d D, c.prog.definitions[d]? = some D →
      c.prog.definitions.length ≤ c.prog.dnum A d + m →
      (answerInstances es d).card ≤ c.prog.framesOf A L.rows d := by
    intro m
    induction m with
    | zero =>
      intro d D hD hlen
      have := (List.getElem?_eq_some_iff.mp hD).1
      have := c.prog.dnum_lt_length hacc.hscope this
      omega
    | succ m ih =>
      intro d D hD hlen
      have hc : ∀ (q : Nat) (D' : Definition), c.prog.definitions[q]? = some D' →
          c.prog.dnum A d + 1 ≤ c.prog.dnum A q →
          (answerInstances es q).card ≤ c.prog.framesOf A L.rows q :=
        fun q D' hD' hq => ih q D' hD' (by omega)
      refine card_answerInstances_le hacc.hscope hacc.htyped hS.intake hR hX d ?_
      intro p D' hD' ro hro ν hν hap
      have hpd : c.prog.dnum A d + 1 ≤ c.prog.dnum A p := by
        obtain ⟨o, ho, h1⟩ := rootNodes_occ (Memo.ofEntries es) (answerInstances es p)
          (c.prog.framesOf A L.rows p) ro ν hν
        have hr : ro.2 ∈ D'.roots A p := List.mem_map_of_mem hro
        cases hf : ν.1 with
        | apply f n args =>
          have hfd : f = d := by simpa [isApplyOf, projN, hf] using hap
          have := apply_lt hacc.hscope hD' hr 0 ho (f := f) (n := n) (args := args) (h1.trans hf)
          subst hfd
          omega
        | _ => simp [isApplyOf, projN, hf] at hap
      exact totals_hn T (c.prog.dnum A d + 1) hc p D' hD' hpd ro hro ν hν
  intro d D hD
  exact key c.prog.definitions.length d D hD (by have := (List.getElem?_eq_some_iff.mp hD).1; omega)

end BoundProof

/-- **The length bound** (`Program.bound`): an answer in which every entry is swept or read by a later
one has at most as many entries as the bound of the program. -/
theorem answerWithinBound (c : Ctx) (A : Annotations) (L : Limits) (hS : Setup c A L)
    (es : List Entry) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i) :
    es.length ≤ c.prog.bound A L.rows := by
  have T := BoundProof.tot_answer hS hA hall
  exact BoundProof.entries_le_bound c.prog A L.rows (Memo.ofEntries es) (BoundProof.answerInstances es) es hA.1
    (BoundProof.count_answer hS hA hall)
    (fun d D hD ro hro n hn => BoundProof.totals_hn T 0 (fun q D' hq _ => BoundProof.count_answer hS hA hall q D' hq)
      d D hD (Nat.zero_le _) ro hro n hn)
    (BoundProof.answer_cover hS hA hall)

end Lemma.Ir
