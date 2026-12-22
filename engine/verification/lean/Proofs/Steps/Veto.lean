module
public import Proofs.Veto
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.GivenCells
public import Proofs.Machine.History
import all Aeneas.Data.List.List

/-! Inspect a value or a shared slice of source ids. Each iteration
examines one source, stopping at the first missing requirement. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Link.HeapSpec Lemma.Ir

/-! ## `has_present` -/

/-- A requirement of the Rust is `Present` exactly when the requirement it stands for is
`present`. -/
theorem reqRep_present {nodes : List ir.program.Node} {heap : eval.heap.Heap} {r : eval.heap.Req}
    {q : Requirement} (h : ReqRep nodes heap r q) : r = .Present ↔ q = .present := by
  constructor
  · rintro rfl
    cases q <;> simp [ReqRep] at h ⊢
  · rintro rfl
    cases r <;> simp [ReqRep] at h ⊢

/-- Each continuation examines exactly one more source. The loop
can stop early only at a missing requirement. -/
def SourceVisit (ss : List Source) (q : Bool × Usize) :
    ControlFlow (Bool × Usize) Bool → Prop
  | .done b => b = q.1 ∧ (b = true ∨ q.2.val = ss.length)
  | .cont t => q.1 = false ∧ t.2.val = q.2.val + 1 ∧ t.2.val ≤ ss.length ∧
    ∃ src, ss[q.2.val]? = some src ∧ (t.1 = true ↔ src.requirement = .present)

def SourceScan (heap : eval.heap.Heap) (v : Usize) (ss : List Source) (b : Bool) : Prop :=
  ∃ L, heap.sources_of v = ok L ∧ L.val.length = ss.length ∧
    Lemma.Machine.History (fun q : Bool × Usize =>
      eval.outcomes.has_present_loop.body heap L q.1 q.2) (SourceVisit ss) (false,0#usize) b

/-- `has_present`: whether a violation has a `present` source (`Outcome.HasPresent`). -/
theorem has_present_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize}
    {ss : List Source} (h : SourcesRep nodes heap v.val ss) :
    eval.outcomes.has_present heap v ⦃ b =>
      SourceScan heap v ss b ∧ (b = true ↔ ∃ s ∈ ss, s.requirement = .present) ⦄ := by
  obtain ⟨sp, hc, hin, hf⟩ := h
  unfold eval.outcomes.has_present
  have hso : eval.heap.Heap.sources_of heap v ⦃ r => r.val = S1OutSrcs heap (.Violation v) ⦄ :=
    s1_sources_of heap (.Violation v) ⟨sp, hc, hin⟩
  obtain ⟨L, hL, hLv⟩ := spec_imp_exists hso
  simp only [S1OutSrcs, hc] at hLv
  rw [hL, bind_ok]
  have hf' : List.Forall₂ (SourceRep nodes heap) (L.val.map (·.val)) ss := by
    rw [hLv]; exact hf
  have hlen : L.val.length = ss.length := by
    have := hf'.length_eq; simpa using this
  unfold eval.outcomes.has_present_loop
  apply spec_mono (Lemma.Machine.history
    (post := fun b => b = true ↔ ∃ s ∈ ss, s.requirement = .present)
    (work := SourceVisit ss)
    (measure := fun q : Bool × Usize => L.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ L.val.length ∧
      (q.1 = true ↔ ∃ s ∈ ss.take q.2.val, s.requirement = .present))
    _ _ ?_ ?_) (fun b h => ⟨⟨L,hL,hlen,h.1⟩,h.2⟩)
  · rintro ⟨fd, k⟩ ⟨hk, hfd⟩
    dsimp only at hk hfd ⊢
    unfold eval.outcomes.has_present_loop.body
    cases fd with
    | true =>
      simp only [↓reduceIte, spec_ok, true_iff]
      obtain ⟨s, hs, hsp⟩ := hfd.mp rfl
      exact ⟨⟨rfl,.inl rfl⟩,s,List.mem_of_mem_take hs,hsp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnone : ¬ ∃ s ∈ ss.take k.val, s.requirement = .present := fun h => by
        simpa using hfd.mpr h
      by_cases hlt : k < Slice.len L
      · simp only [hlt, ↓reduceIte]
        have hlt' : k.val < L.val.length := by
          have e := Slice.len_val L
          have : k.val < (Slice.len L).val := hlt
          rw [e] at this; exact this
        obtain ⟨u, hu⟩ : ∃ u, L.val[k.val]? = some u := ⟨_, List.getElem?_eq_getElem hlt'⟩
        rw [slice_index_ok hu, bind_ok]
        have hkss : k.val < ss.length := by omega
        obtain ⟨src, hsrc⟩ : ∃ src, ss[k.val]? = some src := ⟨_, List.getElem?_eq_getElem hkss⟩
        obtain ⟨uu, huu, hrep⟩ := Lemma.Link.forall₂_getElem?' hf' hsrc
        have huu' : uu = u.val := by
          rw [List.getElem?_map, hu] at huu; simp at huu; exact huu.symm
        subst huu'
        obtain ⟨j, r, subj, q, hcell, hsq, hr⟩ : ∃ j r subj q,
            heap.cells.val[u.val]? = some (.Source j r) ∧ src = ⟨subj, q⟩ ∧
              ReqRep nodes heap r q := by
          cases hrep with
          | mk h hs hr => exact ⟨_, _, _, _, h, rfl, hr⟩
        rw [given_index_cell heap u _ hcell, bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by
          have : L.val.length ≤ Usize.max := L.property
          simp; omega)
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        have htake : ss.take k1.val = ss.take k.val ++ [src] := by
          rw [hk1', List.take_succ_eq_append_getElem hkss]
          rw [List.getElem?_eq_getElem hkss] at hsrc
          rw [Option.some.inj hsrc]
        have hpre := reqRep_present hr
        have hq : src.requirement = q := by rw [hsq]
        simp only
        have hk1l : k1.val ≤ L.val.length := by omega
        split <;> (rw [bind_ok, hk1, bind_ok, spec_ok]; unfold SourceVisit
                   refine ⟨⟨rfl,hk1',by dsimp only; omega,src,hsrc,?_⟩,⟨hk1l, ?_⟩,by dsimp only; omega⟩) <;>
          first
          | (show true = true ↔ src.requirement = .present
             exact iff_of_true rfl (hq.trans (hpre.mp rfl)))
          | (show false = true ↔ src.requirement = .present
             exact iff_of_false (by decide) (fun h => absurd (hpre.mpr (hq.symm.trans h)) (by simp)))
          | (simp only [htake, List.mem_append, List.mem_singleton, true_iff]
             exact ⟨src, Or.inr rfl, by rw [hq]; exact hpre.mp rfl⟩)
          | (simp only [htake, List.mem_append, List.mem_singleton, Bool.false_eq_true, false_iff]
             rintro ⟨s, hs | rfl, hsp⟩
             · exact hnone ⟨s, hs, hsp⟩
             · rw [hq] at hsp; exact absurd (hpre.mpr hsp) (by simp))
      · simp only [hlt, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
        have hk' : k.val = ss.length := by
          have e := Slice.len_val L
          have : ¬ k.val < (Slice.len L).val := hlt
          rw [e] at this
          have : ¬ k.val < L.val.length := this
          omega
        rw [hk', List.take_length] at hnone
        exact ⟨⟨rfl,.inr hk'⟩,hnone⟩
  · exact ⟨by simp, by simp⟩

/-- Count actual calls to the extracted loop body. Every continuation
visits the next source. There is one final check, with no source read. -/
private theorem source_visits {ss : List Source} {q : Bool × Usize} {b : Bool}
    {body : Bool × Usize → Result (ControlFlow (Bool × Usize) Bool)}
    (trace : Lemma.Machine.History body (SourceVisit ss) q b) (small : q.2.val ≤ ss.length) :
    ∃ n : Nat, ∃ state : Nat → Bool × Usize, state 0 = q ∧
      q.2.val + n ≤ ss.length ∧ (b = false → q.2.val + n = ss.length) ∧
      (∀ j, j < n → (state j).1 = false ∧ (state j).2.val = q.2.val + j ∧
        body (state j) = ok (.cont (state (j+1)))) ∧
      body (state n) = ok (.done b) := by
  induction trace with
  | @stop s t call last =>
    refine ⟨0,fun _ => s,rfl,small,?_,by simp,call⟩
    intro rejected
    exact last.2.resolve_left (by simp [rejected])
  | @more s u t call turn tail ih =>
    obtain ⟨no,advance,room,_⟩ := turn
    obtain ⟨n,states,initial,limit,all,visits,done⟩ := ih room
    refine ⟨n+1, fun j => Nat.casesOn j s states,rfl,by omega,?_,?_,done⟩
    · intro h
      have := all h
      omega
    · rintro (_|j) hj
      · exact ⟨no,rfl,by change body s = ok (.cont (states 0)); rw [initial,call]⟩
      · obtain ⟨empty,pos,body⟩ := visits j (Nat.lt_of_succ_lt_succ hj)
        exact ⟨empty,show (states j).2.val = s.2.val + (j+1) by omega,body⟩

theorem SourceScan.bound {heap : eval.heap.Heap} {v : Usize} {ss : List Source} {b : Bool}
    (scan : SourceScan heap v ss b) :
    ∃ L n, ∃ state : Nat → Bool × Usize, heap.sources_of v = ok L ∧ state 0 = (false,0#usize) ∧
      n ≤ ss.length ∧ (b = false → n = ss.length) ∧
      (∀ j, j < n → (state j).1 = false ∧ (state j).2.val = j ∧
        eval.outcomes.has_present_loop.body heap L false (state j).2 =
          ok (.cont (state (j+1)))) ∧
      eval.outcomes.has_present_loop.body heap L (state n).1 (state n).2 = ok (.done b) := by
  obtain ⟨L,call,_,trace⟩ := scan
  obtain ⟨n,state,start,limit,all,visits,done⟩ := source_visits trace (by simp)
  refine ⟨L,n,state,call,start,by simpa using limit,by simpa using all,?_,done⟩
  intro j hj
  obtain ⟨empty,pos,body⟩ := visits j hj
  exact ⟨empty,by simpa using pos,by rw [← empty]; exact body⟩

/-- The scan is defined on a represented operand, with no global
heap-room or machine-width hypothesis. -/
theorem veto_status_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {o : eval.outcome.Outcome} {O : Outcome} (h : OutcomeRep nodes heap o O) :
    eval.outcomes.veto_status heap o = ok O.vetoStatus := by
  cases h with
  | val => rfl
  | @violation v ss ne hs =>
    obtain ⟨b, hb, _, hv⟩ := spec_imp_exists (has_present_spec hs)
    unfold eval.outcomes.veto_status
    simp only
    rw [hb, bind_ok]
    have eq : b = true ↔ (Outcome.violation ss ne).HasPresent := hv
    cases b with
    | true =>
      rw [Outcome.vetoStatus_none.mpr (eq.mp rfl)]
      rfl
    | false =>
      have final := Outcome.allFinal_of_not_hasPresent (mt eq.mpr (by decide))
      rw [Outcome.vetoStatus_true.mpr ⟨(by intro v e; cases e), final⟩]
      rfl

end Lemma.Link
