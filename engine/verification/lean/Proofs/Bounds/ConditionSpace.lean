module
public import Proofs.Bounds.ConditionKeys
public import Proofs.Bounds.AnswerLimit

/-! The same vectors suffice for successive keys and successive guards.
The number of passes multiplies edge traffic, not the capacity needed for
one pass. These are bounds on individual allocations. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Aeneas.Std Lemma.Link Lemma.eval query.conditions Lemma.Machine BoundProof
open PatternWitness PatternWitness.Work QueryDepthW QueryDepthW.Rank

variable {c : Ctx} {es : List Entry} {h : heap.Heap} {region : Region c} {v : Indices}
  {guards : List Place} {ids : List Usize} {keys : List Key} {π : Place} {retained : Nat}

/-- The memo has one row per place. The only doubled vote is at a
one-test choice, which may have four edges for three children. -/
noncomputable def edgeLimit (P : Program) (entries : Nat) : Nat :=
  entries * max 4 P.mostParts

theorem traffic_bound_of_total (setup : Setup c c.ann) (law : TotalLaw c es) :
    Conditions.traffic (es.map Entry.place) ≤ edgeLimit c.prog es.length := by
  rw [edgeLimit,← List.length_map (f := Entry.place)]
  apply traffic_arity
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,_,occ⟩ := Works.good_occR (RKA.answer_good_w0 setup law (stepHyp setup) e he)
  exact Program.parts_le (Works.occR_hasExpr occ)

noncomputable def entryLimit (c : Ctx) := placeCount c c.ann (listLimit c c.ann)

/-- Candidate IDs are heap indices. Entries may also cover guards
provided the caller never repeats a guard. -/
noncomputable def passLimit (c : Ctx) (retained : Nat) :=
  (answerBound c + retained + 1) * (2 * (entryLimit c + 1))

theorem structural_schedule (setup : Setup c c.ann) (law : TotalLaw c es)
    (pool : Pool region h es v) (cells : h.cells.val.length ≤ QueryContract.totalWork c + retained)
    (pairs : List.Forall₂ (fun id k => PathRep h id.val k) v.val keys)
    (mapped : Row (es.map Entry.place) ids guards) (once : guards.Nodup) :
    (schedule π guards keys).length ≤ passLimit c retained := by
  have heap := cells.trans (Nat.add_le_add_right (inherited_bound setup) _)
  rw [schedule_length,← pairs.length_eq]
  exact Nat.mul_le_mul (Nat.add_le_add_right (pool.length.trans heap) _)
    (Nat.mul_le_mul_left _
      (Nat.add_le_add_right ((guard_count mapped once).trans (entries_bound setup law)) _))

theorem structural_traffic [DecidableEq Place] (setup : Setup c c.ann) (law : TotalLaw c es)
    (seeds : Place → RequiredKeys) {visits : List (Key × Place × Bool)}
    (sub : visits.Sublist (schedule π guards keys))
    (limit : (schedule π guards keys).length ≤ passLimit c retained) :
    (visits.map fun p => passTraffic c.prog es (fun y => (seeds y).test p.1) p.2).sum ≤
      passLimit c retained * edgeLimit c.prog (entryLimit c) := by
  have bound := schedule_bound law seeds sub
  exact bound.2.1.trans (bound.2.2.trans (Nat.mul_le_mul (sub.length_le.trans limit)
    ((traffic_bound_of_total setup law).trans (Nat.mul_le_mul_right _ (entries_bound setup law)))))

/-- The counter and reverse-row vectors and the alignment and seed
bitmaps have one cell per entry. A reverse row may contain all the votes.
A selected key list requires at most one slot per candidate. -/
def scratchBytes (word stride bit : Usize) (entries bound : Nat) : Nat :=
  max (max (bound * word.val) ((bound + 1) * 96))
    (max (16 * 8) (entries * max word.val (max stride.val bit.val)))

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {word slot stride bit : Usize} {entries bound : Nat}

theorem ready_for_of_bytes {charge : Nat} (merge : MergeHost host m live word slot)
    (rows : FreshHost Indices host m live stride) (bits : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits) (count : es.length ≤ entries)
    (small : charge ≤ bound)
    (room : scratchBytes word stride bit entries bound < 2 ^ (m.bits - 1)) :
    Ready host m live word slot stride bit bound es charge := by
  simp only [scratchBytes,max_lt_iff] at room
  have index : bound + 2 ≤ Usize.max := by
    have lim : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
    have := Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.sub_le m.bits 1)
    omega
  have fits : ∀ s ≤ max word.val (max stride.val bit.val),
      es.length * s < 2 ^ (m.bits - 1) :=
    fun _ le => lt_of_le_of_lt (Nat.mul_le_mul count le) room.2.2
  exact ⟨⟨merge,width,index,room.1.1,room.1.2,room.2.1⟩,rows,bits,small,
    fits _ (le_max_left _ _), fits _ (le_max_of_le_right (le_max_left _ _)),
    fits _ (le_max_of_le_right (le_max_right _ _))⟩

theorem ready_of_bytes (merge : MergeHost host m live word slot)
    (rows : FreshHost Indices host m live stride) (bits : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits) (count : es.length ≤ entries)
    (small : Conditions.traffic (es.map Entry.place) ≤ bound)
    (room : scratchBytes word stride bit entries bound < 2 ^ (m.bits - 1)) :
    Ready host m live word slot stride bit bound es := by
  exact ready_for_of_bytes merge rows bits width count small room

theorem active_ready_of_bytes (merge : MergeHost host m live word slot)
    (rows : FreshHost Indices host m live stride) (bits : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits) (count : es.length ≤ entries)
    (small : activeTraffic region es ≤ bound)
    (room : scratchBytes word stride bit entries bound < 2 ^ (m.bits - 1)) :
    ActiveReady region host m live word slot stride bit bound es := by
  exact ready_for_of_bytes merge rows bits width count small room

/-- The candidate set may already contain every path before it merges
the next row. Both sets are bounded by the same heap length. -/
noncomputable def scratchLimit (c : Ctx) (retained : Nat) :=
  max (edgeLimit c.prog (entryLimit c)) (2 * (answerBound c + retained))

theorem ready_of_program (setup : Setup c c.ann) (law : TotalLaw c es)
    (merge : MergeHost host m live word slot)
    (rows : FreshHost Indices host m live stride) (bits : FreshHost Bool host m live bit)
    (width : m.bits = Usize.numBits)
    (room : scratchBytes word stride bit (entryLimit c) (scratchLimit c retained) <
      2 ^ (m.bits - 1)) :
    Ready host m live word slot stride bit (scratchLimit c retained) es := by
  have len := entries_bound setup law
  exact ready_of_bytes merge rows bits width len (le_max_of_le_left
    ((traffic_bound_of_total setup law).trans (Nat.mul_le_mul_right _ len))) room

theorem candidate_room (setup : Setup c c.ann)
    (cells : h.cells.val.length ≤ QueryContract.totalWork c + retained) :
    h.cells.val.length + h.cells.val.length ≤ scratchLimit c retained := by
  have heap := cells.trans (Nat.add_le_add_right (inherited_bound setup) _)
  apply le_max_of_le_right
  rw [two_mul]
  exact Nat.add_le_add heap heap

end Lemma.Ir.Execution.Conditions
