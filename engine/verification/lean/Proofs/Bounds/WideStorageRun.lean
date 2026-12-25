module
public import Proofs.Bounds.WideStorageCharge

/-! The full checked schedule covers both outcomes at every guard, even
on a cache hit or after an early return. Each charge is attached to a
call on the real host, for any history at which it is reached. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.eval query.conditions query.machine PatternWitness PatternWitness.Work PlanRoom

variable {c : Ctx} {es : List Entry} {memo : outcome.Memo} {W : query.world.World}
  {h : heap.Heap} {ms : Requireds} {ps : List Place} {root : outcome.Place} {π : Place}
  {target : Usize} {before : Closed}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {stride word slot bit : Usize}

/-- For each charged slot the guard index resolves to its place. The
label bitmap and alignment from the enclosing loops suffice to run
the checked decision and interpret its cut whenever restriction succeeds. -/
def ChargedDecision (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (ctx : context.Ctx) (h : heap.Heap) (memo : outcome.Memo) (target : Usize)
    (seeds : Slice Bool) (d : Region c) (es : List Entry) (π : Place)
    (raw : GivenAt × Usize × Bool) (p : FieldVisit) : Prop :=
  Charges es raw p ∧
  ∀ free same : Slice Bool, FlagsFor (es.map Entry.place) free.val (labelBit c.prog (fieldOf raw.1)) →
    same.val.length = es.length → Aligned c.prog es p.2.1 same.val →
    (∀ state prior, live state prior → Passed m prior →
      Candidate.survives (cells.FrameBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
        (plan.typing.Slot.Blanket _ host) ⟨memo,seeds,free,target⟩ ctx h same raw.2.2 state ⦃ r =>
          Verdict m live prior h (WideRows.survives c π p.2.1 p.1 p.2.2) r ⦄) ∧
    ∀ blocked : Indices,
      Decides es (fun q => d.active q → WideSplit c c.ann p.2.1 (.decision raw.2.2) q) blocked →
      ExclusionFlags es ⟨free,blocked.deref,same,raw.2.2⟩ (fieldFacts d p) p.2.1
        (fun q => !labelBit c.prog p.1 q)

theorem WideRows.checked_field_resources
    (rows : WideRows c W.ctx.program.exprs.nodes.val W h ms ps)
    (inside : rows.region.active π) (input : QueryInputs W.ctx h c memo es root π)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (enabled : shouldFilter W ms before)
    {a : Answers} {bits : alloc.vec.Vec Bool} {ids : Indices}
    (built : WideColumns rows.region es a bits) (picked : Selected rows.region es ids)
    (count : before.givens.val.length ≤ fieldLimit c π)
    (made : ms.made.val.length ≤ fieldLimit c π)
    (merge : MergeHost host m live word slot)
    (headers : FreshHost Indices host m live stride) (marks : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits)
    (room : fieldScratchBytes word stride bit c π < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior) :
    (afterFilter before (checkedFilter host W.ctx h memo target before state ids bits)
      ⦃ RefineResult m live prior c π es before h (directRefine W h memo target before ms) ⦄) ∧
    ∃ guards, Row (es.map Entry.place) ids.val guards ∧
      let visits := fieldSchedule before.givens.val π guards
      let sent := (visits.map fun p => fieldTraffic rows.region es (fieldFacts rows.region p) p).sum
      let edges := (visits.map fun p => fieldEdges rows.region es (fieldFacts rows.region p) p).sum
      List.Forall₂ (ChargedDecision host m live W.ctx h memo target bits.deref rows.region es π)
        (fieldSlots before.givens.val target ids) visits ∧
      visits.length ≤ fieldPassLimit c π ∧
      visits.length * es.length ≤ fieldPassLimit c π * entryLimit c ∧
      sent ≤ edges ∧ edges ≤ fieldTrafficLimit c π := by
  obtain ⟨guards,mapped⟩ := picked.mapped
  have edges := rows.field_edges input.setup input.total made
  have ready := active_ready_of_bytes merge headers marks width
    (Lemma.Machine.entries_bound input.setup input.total) (le_max_of_le_right edges) room
  refine ⟨rows.checked_filtered inside input atTarget enabled built picked
    (le_max_of_le_left count) ready here paid,guards,mapped,?_,?_⟩
  · refine (fieldSlots_charged before.givens.val atTarget mapped).imp ?_
    intro raw p pair
    refine ⟨pair,?_⟩
    intro free same initial length aligned
    rw [pair.1] at initial
    rw [pair.2.2]
    exact ⟨fun _ _ active grants => rows.checked_survives inside input
      (fun q _ => wideBit_spec _ q) built.marks atTarget initial length aligned ready active grants,
      fun _ decided => fieldFacts_flags rows.region p initial length aligned decided⟩
  · exact rows.field_resources input.setup input.total made count picked mapped (.refl _)
      (fieldFacts rows.region) (fun p _ y _ => fieldFacts_active rows.region p y)

end Lemma.Ir.Execution.Conditions
