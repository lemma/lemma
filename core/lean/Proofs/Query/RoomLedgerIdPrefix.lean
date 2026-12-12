module
public import Proofs.Query.RoomLedger
public import Proofs.Query.RustWorldDemand

/-! The slot budget before an ID lookup, including old IDs after a representative changes. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Link.QueryTable Lemma.Link.RoomLedger

/-- All occupied slots have an origin that remains counted when more representatives
are chosen on this prefix. No decision is required about a different first representative. -/
def PrefixSlots (admissible : List Key → Prop) (ids : List Key → Place → Prop)
    (T : List Key) (ps : List Place) : Prop :=
  ∀ Tf, T <+: Tf → admissible Tf → ∀ π ∈ ps, ids Tf π

theorem PrefixSlots.extend {admissible ids T T' ps}
    (slots : PrefixSlots admissible ids T ps) (extension : T <+: T') :
    PrefixSlots admissible ids T' ps :=
  fun Tf pre => slots Tf (extension.trans pre)

/-- The fresh candidate and every old slot fit together in the count at the current
prefix. This inequality is available before evaluating the translated lookup. -/
theorem prefixSlots_room {admissible ids T ps} (slots : PrefixSlots admissible ids T ps)
    (run : admissible T) (distinct : ps.Nodup) {π : Place} (fresh : π ∉ ps)
    (origin : ids T π) {s : Finset Place} (paid : ∀ τ, ids T τ → τ ∈ s) :
    ps.length + 1 ≤ s.card := by
  have fits := length_le_card (List.nodup_cons.mpr ⟨fresh,distinct⟩) (s := s) (by
    intro τ hm
    rcases List.mem_cons.mp hm with rfl | old
    · exact paid _ origin
    · exact paid _ (slots T (List.prefix_refl _) run _ old))
  exact fits

/-- The slot allocated on a cache miss is the old table length. Its flags
force a fresh recall down the immediate unfinished branch. -/
theorem fresh_id_flags {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W W' : eval.query.world.World} {w : World} {wid : Bool} {T : List Key}
    {ps : List Place} {raw : Place} {i : Usize} (world : WorldRep nodes heap W w wid ps T)
    (fresh : raw ∉ ps) (slot : (ps ++ [raw])[i.val]? = some raw) (pad : Padded W W' 1) :
    i.val = ps.length ∧ W'.finished.val[i.val]? = some false ∧ W'.canon.val[i.val]? = some none := by
  have above : ps.length ≤ i.val := by
    by_contra! lt
    rw [List.getElem?_append_left lt] at slot
    exact fresh (List.mem_of_getElem? slot)
  have below := (List.getElem?_eq_some_iff.mp slot).1
  simp only [List.length_append,List.length_singleton] at below
  have pos : i.val = ps.length := by omega
  obtain ⟨_,_,_,_,_,_,rfl,hc,_,hf,_⟩ := pad
  refine ⟨pos,?_,?_⟩
  · rw [hf,List.getElem?_append_right (by rw [world.finishedLen]; exact above),world.finishedLen,pos]
    simp
  · rw [hc,List.getElem?_append_right (by rw [world.canonLen]; exact above),world.canonLen,pos]
    simp

/-- Intern a place, preserving the complete prefix invariant. A cached hit uses
its old slot. Only an absent place requires a new stable origin. -/
theorem world_id_slots_at {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {w : World} {wid : Bool} {T : List Key} {ps : List Place}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (world : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    {admissible ids budget} (slots : PrefixSlots admissible ids budget ps) (run : admissible budget)
    (origin : π ∉ ps → ∀ Tf, budget <+: Tf → admissible Tf → ids Tf π)
    {s : Finset Place} (paid : ∀ τ, ids budget τ → τ ∈ s) (room : s.card + 2 ≤ Usize.max) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', (ps' = ps ∨ (π ∉ ps ∧ ps' = ps ++ [π])) ∧
      ps'[r.1.val]? = some π ∧ WorldRep nodes heap r.2 w wid ps' T ∧
      Padded W r.2 (ps'.length - ps.length) ∧ ps <+: ps' ∧ PrefixSlots admissible ids budget ps' ⦄ := by
  have pre := List.prefix_refl budget
  have bound : ps.length + 2 ≤ Usize.max := by
    by_cases hit : π ∈ ps
    · have h := length_le_card world.table.2.1 (s := s)
        (fun τ mem => paid τ (slots budget pre run τ mem))
      omega
    · have h := prefixSlots_room slots run world.table.2.1 hit (origin hit budget pre run) paid
      omega
  refine spec_mono (world_id_spec hn hw world hp bound) ?_
  rintro r ⟨out,change,atId,rep,pad,pref⟩
  refine ⟨out,change,atId,rep,pad,pref,?_⟩
  rcases change with rfl | ⟨fresh,rfl⟩
  · exact slots
  · intro Tf ext hr τ mem
    rcases List.mem_append.mp mem with old | ins
    · exact slots Tf ext hr τ old
    · cases List.mem_singleton.mp ins
      exact origin fresh Tf ext hr

/-- Intern a place, preserving the complete prefix invariant. A cached hit uses
its old slot. Only an absent place requires a new stable origin. -/
theorem world_id_prefix_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {w : World} {wid : Bool} {T : List Key} {ps : List Place}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (world : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    {admissible ids} (slots : PrefixSlots admissible ids T ps) (run : admissible T)
    (origin : π ∉ ps → ∀ Tf, T <+: Tf → admissible Tf → ids Tf π)
    {s : Finset Place} (paid : ∀ τ, ids T τ → τ ∈ s) (room : s.card + 2 ≤ Usize.max) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', (ps' = ps ∨ (π ∉ ps ∧ ps' = ps ++ [π])) ∧
      ps'[r.1.val]? = some π ∧ WorldRep nodes heap r.2 w wid ps' T ∧
      Padded W r.2 (ps'.length - ps.length) ∧ ps <+: ps' ∧ PrefixSlots admissible ids T ps' ⦄ :=
  world_id_slots_at hn hw world hp slots run origin paid room

end Lemma.Link.QueryWorld
