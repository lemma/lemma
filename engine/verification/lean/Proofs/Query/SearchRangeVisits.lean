module
public import Proofs.Query.SearchRangeWrites
public import Proofs.Machine.BytesSearchRun

/-! Search prefixes retain ranges across suspension and witness construction. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.query.astep

namespace Lemma.Link.QuerySearch

open HeapSpec

namespace RangeWrites

variable {h hv : eval.heap.Heap}

theorem raise {ctx f req o} (work : RaisePath ctx h f req o hv)
    (bound : ∀ rd, eval.heap.req_draft req = ok rd →
      ∀ n ∈ reqDraftIdLens rd, n * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, subject, _, draft, source, _, violation⟩ := work
  exact ((intern subject.1 trivial).trans (intern source.1 (bound _ draft))).trans
    (intern violation.1 (by change 1 * idBytes ≤ AddressWidth.w32.roomLimit; decide))

theorem witnesses {ctx q rep mode} (work : WitnessWrites ctx h q rep mode hv) :
    RangeWrites h hv := by
  unfold WitnessWrites at work
  cases rep with
  | Single => subst hv; exact same _
  | Plain final parts =>
    cases final <;> cases mode <;> dsimp only at work
    all_goals
      first
      | (subst hv; exact same _)
      | (obtain ⟨_, made⟩ := work
         exact raise made (by intro rd eq; cases Result.ok_injective eq; simp [reqDraftIdLens]))
  | Top =>
    obtain ⟨_, _, make, tail⟩ := work
    have front := raise make (by intro rd eq; cases Result.ok_injective eq; simp [reqDraftIdLens])
    cases mode with
    | Values => exact False.elim tail
    | Pass => subst hv; exact front
    | Cond =>
      obtain ⟨_, _, _, yes, no⟩ := tail
      exact (front.trans (intern yes.1 trivial)).trans (intern no.1 trivial)

theorem size {ctx m p measure unit} (work : SizeWrites ctx h m p measure unit hv) :
    RangeWrites h hv := by
  rcases work with ⟨_, _, rfl⟩ | ⟨_, operand, _, _, _, result⟩
  · exact same _
  cases operand with
  | Violation => exact result.1.symm ▸ same _
  | Val =>
    have limit : ∀ v o, ScaleLimit ctx h p.frame v o hv → RangeWrites h hv := by
      rintro v o ⟨ids, _, shape, work⟩
      refine raise work ?_
      intro rd eq
      cases Result.ok_injective eq
      simp [reqDraftIdLens, shape]
      decide
    rcases result with ⟨_,_,_,hit⟩ | ⟨_,_,_,_,_,hit | pass | fail⟩ | ⟨_,_,pass | fail⟩
    · exact limit _ _ hit
    · exact limit _ _ hit
    · exact pass.1.symm ▸ same _
    · exact raise fail (by intro rd eq; cases Result.ok_injective eq; simp [reqDraftIdLens])
    · exact pass.1.symm ▸ same _
    refine raise fail ?_
    intro rd eq
    unfold eval.heap.req_draft at eq
    obtain ⟨_, _, eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    simp [reqDraftIdLens]

theorem member {ctx i l} (work : RawMember ctx h i l hv) : RangeWrites h hv := by
  obtain ⟨_, _, _, _, _, _, write⟩ := work
  exact intern write.2.1 trivial

theorem append {vs o} (work : ListAppendPath h vs o hv)
    (cap : ∀ a b m n, vs.index_usize 0#usize = ok a → vs.index_usize 1#usize = ok b →
      eval.cells.list_len h a = ok (some m) → eval.cells.list_len h b = ok (some n) →
      (m.val + n.val) * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ga, gb, lm, ln, first, last, len, put, _⟩ := work
  have one : ∀ side a i x b, AppendWrite vs side a i x b → RangeWrites a b := by
    rintro side a i x b ⟨_, _, elt⟩
    exact element elt
  refine ((builder first (one _)).trans (builder last (one _))).trans (intern put.1 ?_)
  simpa [DraftRanges, len] using cap _ _ _ _ ga gb lm ln

theorem take {v wanted n o} (work : TakePath h v wanted n o hv)
    (cap : min wanted.val n.val * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨_, _, _, _, path, len, put, _⟩ := work
  refine (history Prod.fst Prod.snd path ?_).trans (intern put.1 ?_)
  · rintro ⟨heap, ts, i⟩ r ⟨_, _, _, step⟩
    rcases r with ⟨heap', v', j⟩ | y
    · obtain ⟨_, _, elt⟩ := step
      exact element elt
    · subst y; exact same _
  · simpa [DraftRanges, len] using cap

theorem move {look p mode s u} (trace : SearchMove look p mode s u)
    (visit : ∀ result out, RawWork look.ctx s.1 s.2.2.1 p result out → RangeWrites s.1 out) :
    RangeWrites s.1 u.1 := by
  cases trace with
  | gather _ raw => exact visit _ _ raw
  | miss _ raw => exact visit _ _ raw
  | empty _ raw _ _ made => exact (visit _ _ raw).trans (witnesses made)
  | push _ raw _ _ made => exact (visit _ _ raw).trans (witnesses made)

end RangeWrites

/-- At the final pop the completed search has paid for the heap. At a live
node the current rank gives the cumulative charge before the next step. -/
theorem visit_room_at {seed look p mode L paid dt s Lim}
    (path : Visits seed look p mode L paid dt s)
    (fit : HeapRanges s.1)
    (wit : WitBound L) (loop : LoopRoom L Lim look.reps)
    (charge : SearchCharge L look.ctx p paid)
    (cap : Lim * bCell ≤ AddressWidth.w32.roomLimit) :
    HeapStepRoom s.1 := by
  obtain ⟨h, d, m, c, g, v, t, b⟩ := s
  obtain ⟨_, wf, _, _, live, final, _⟩ := path.last.1
  refine HeapRanges.stepRoomAt (h := h) fit ((Nat.mul_le_mul_right _ ?_).trans cap) wf
  cases b with
  | false =>
    exact cells_le_lim loop le_rfl (grow_mono_c (final rfl).2 (charge.room _ le_rfl))
  | true =>
    obtain ⟨_, _, rep, _, grow⟩ := live rfl
    obtain ⟨_, _, _, _, ⟨_, rank, _⟩, _⟩ := live_facts wit rep
    exact cells_le_lim loop rank.le (grow_mono_c grow (charge.room _ rank.le))

theorem visit_room {seed look p mode L paid dt s Lim N cells base}
    (path : Visits seed look p mode L paid dt s)
    (fit : HeapRanges s.1)
    (wit : WitBound L) (loop : LoopRoom L Lim look.reps)
    (charge : SearchCharge L look.ctx p paid)
    (admit : L.c.prog.queryRoom L.c.ann N cells base ≤ AddressWidth.w32.roomLimit)
    (limit : Lim ≤ base + Hq L.c.prog L.c.ann N cells) :
    HeapStepRoom s.1 :=
  visit_room_at path fit wit loop charge ((Nat.mul_le_mul_right _ limit).trans (requestHeapCharge admit))

end Lemma.Link.QuerySearch
