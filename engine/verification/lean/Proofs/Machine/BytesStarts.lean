module
public import Proofs.Machine.BytesCalls

/-! Package M (the machine): the sets that the inner loops of `placed_from` start with. The
statements of `BytesCalls` (`PlacedFromFit`, `ValuePlacesFit`) quantify each loop over a start set
with a property: the places of the rule of `π0` (`RulePlaces`), the places that `placed_from` gives
(`PlacedStep`), the places found in a swept value (`FoundBy`). `start_sets` shows, in one theorem,
that the set each loop actually starts with has that property: it is the set that the loop before it
ends with (the membership of its invariant, `ReadsInv`, `PartsInv`, `InstancesInv`, `TablesInv`), or
the set of the post of the function called before (`ElemPost`, `SweptPost`), built from the sets
that had the property and the places that the loop adds, each of which has it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- A set whose members are those of a set with a property and others with it has the property. -/
theorem start_of_iff {P R : Place → Prop} {psk ps0 : List Place}
    (h : ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ R π) (h0 : ∀ π ∈ ps0, P π) (hR : ∀ π, R π → P π) :
    ∀ π ∈ psk, P π := by
  intro π hπ
  rcases (h π).mp hπ with h1 | h1
  · exact h0 π h1
  · exact hR π h1

/-- **The start sets of the inner loops of `placed_from`**, from `π0`, with the answer `es1` of the
memo after the run from `π0` (`RunPostK`) and the answer `es` after `add_element_places`
(`ElemPost`, extending `es1`, `PlacedAt`), and the value `w` of `π0` in `es`:
1. `rule_places_loop1` (the parts) starts with the set that `rule_places_loop0` ends with, from no
   places and the reads of the entry of `π0` (`ReadsInv`): places of the rule of `π0`;
2. `add_element_places_loop` starts with the set that `rule_places_loop1` ends with, from those and
   the parts of the expression of `π0` in its frame (`PartsInv`): places of the rule of `π0`;
3. `add_value_places_loop0` starts with the set of `ElemPost`, from that set and the places of the
   body in the frames of the elements (`ElemStep`): places that `placed_from` gives from `π0`;
4. the places it adds are those of `swept_by_value` (`SweptPost`): found in the swept value `w`;
5. `add_value_places_loop1` (the instances) starts with the set that `add_value_places_loop0` ends
   with (`ReadsInv`): places that `placed_from` gives;
6. `add_size_places_loop0` (the tables) starts with the set of a state of `add_value_places_loop1`
   (`InstancesInv` on the heap of the scan, `ScanPost`): places that `placed_from` gives;
7. `add_size_places_loop0_loop0` (the rows) starts with the set of a state of
   `add_size_places_loop0` (`TablesInv`) for an instance `J` inside `w`: places that `placed_from`
   gives. -/
theorem start_sets {ctx : eval.context.Ctx} {c : Ctx} {E es1 es : List Entry} {π0 : Place}
    (hat : PlacedAt c E es π0) (hext : ∃ new, es = es1 ++ new) :
    -- 1
    (∀ (e : Entry) (qs psk : List Place) (n : Nat), e ∈ es1 → e.place = π0 → qs = e.reads →
      (∀ π, π ∈ psk ↔ π ∈ ([] : List Place) ∨ π ∈ qs.take n) → ∀ π ∈ psk, RulePlaces es1 π0 π) ∧
    -- 2
    (∀ (ps0 psk : List Place) (n : Nat), (∀ π ∈ ps0, RulePlaces es1 π0 π) →
      (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ∃ x ∈ π0.expr.framedParts.take n, π = ⟨π0.frame, x⟩) →
      ∀ π ∈ psk, RulePlaces es1 π0 π) ∧
    -- 3
    (∀ (ps1 ps : List Place), (∀ π, π ∈ ps1 ↔ RulePlaces es1 π0 π) →
      (∀ π, π ∈ ps ↔ π ∈ ps1 ∨ ElemStep es π0 π) → ∀ π ∈ ps, PlacedStep c es π0 π) ∧
    -- 4
    (∀ (heap : eval.heap.Heap) (w : Value) r4, SweptPost ctx c E heap w r4 →
      ∃ qs, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r4.2) r4.1.val qs ∧
        ∀ π ∈ qs, FoundBy c w π) ∧
    -- 5
    (∀ (w : Value) (ps0 qs psk : List Place) (n : Nat), Memo.ofEntries es π0 = some (.val w) →
      (∀ π ∈ ps0, PlacedStep c es π0 π) → (∀ π ∈ qs, FoundBy c w π) →
      (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ qs.take n) → ∀ π ∈ psk, PlacedStep c es π0 π) ∧
    -- 6
    (∀ (heap0 : eval.heap.Heap) (x : Usize) (w : Value) (scan : eval.machine.Scan)
      (ps0 psk : List Place) (n : Nat), Memo.ofEntries es π0 = some (.val w) →
      ValueRep ctx.program.exprs.nodes.val heap0 x.val w →
      (∀ j, j ∈ scan.instances.val ↔ ∃ y, ReadyReach heap0 x y ∧ j ∈ heldInstsOf heap0 y) →
      (∀ π ∈ ps0, PlacedStep c es π0 π) →
      (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ∃ y ∈ scan.instances.val.take n,
        InstSizes ctx.program.exprs.nodes.val heap0 c.prog y π) →
      ∀ π ∈ psk, PlacedStep c es π0 π) ∧
    -- 7
    (∀ (w : Value) (J : Instance) (D : Definition) (ps1 psk : List Place) (k : Nat),
      Memo.ofEntries es π0 = some (.val w) → Inside w (.inst J) →
      c.prog.definitions[J.definition]? = some D → (∀ π ∈ ps1, PlacedStep c es π0 π) →
      (∀ π, π ∈ psk ↔ π ∈ ps1 ∨ π ∈ sizePlacesS J ⟨D.members, D.key, D.tables.take k⟩) →
      ∀ π ∈ psk, PlacedStep c es π0 π) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e qs psk n he hep hqs h
    refine start_of_iff h (by simp) (fun π hπ => ?_)
    rw [hqs] at hπ
    exact Or.inl ⟨e, he, hep, List.mem_of_mem_take hπ⟩
  · intro ps0 psk n h0 h
    refine start_of_iff h h0 (fun π hπ => ?_)
    obtain ⟨x, hx, rfl⟩ := hπ
    exact Or.inr ⟨x, List.mem_of_mem_take hx, rfl⟩
  · intro ps1 ps h1 h
    refine start_of_iff h (fun π hπ => hat.rule (rulePlaces_ext hext ((h1 π).mp hπ)))
      (fun π hπ => hat.elem hπ)
  · intro heap w r4 h4
    obtain ⟨-, -, -, -, qs, hqs, -, hmem⟩ := h4
    exact ⟨qs, hqs, fun π hπ => (hmem π).mp hπ⟩
  · intro w ps0 qs psk n hw h0 hqs h
    exact start_of_iff h h0 (fun π hπ => Or.inr ⟨w, hw, Or.inl (hqs π (List.mem_of_mem_take hπ))⟩)
  · intro heap0 x w scan ps0 psk n hw hx himemI h0 h
    refine start_of_iff h h0 (fun π hπ => ?_)
    obtain ⟨y, hy, hs⟩ := hπ
    exact Or.inr ⟨w, hw, Or.inr ((sizedBy_iff (c := c) hx himemI π).mpr
      ⟨y, List.mem_of_mem_take hy, hs⟩)⟩
  · intro w J D ps1 psk k hw hJ hD h1 h
    refine start_of_iff h h1 (fun π hπ => ?_)
    unfold sizePlacesS rowPlacesS at hπ
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hπ
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact Or.inr ⟨w, hw, Or.inr ⟨J, D, t, r, hJ, hD, List.mem_of_mem_take ht, hr, rfl⟩⟩

end Lemma.Machine
