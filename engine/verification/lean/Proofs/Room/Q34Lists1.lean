module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q33Lists

/-! `plan::room` (`query_room`), the loop that gathers the lists of each definition: the definitions
it applies and the definitions of the rows of its row members (`ListsRep`), and from them the lists
that `row_depths` reads (`RhoLists`) and the applications of a definition (`Room.appsOf`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- The lists of the Rust for the definitions: `ap[p]` the definitions that the occurrences of `p`
apply, in order, and `rw[p]` the definitions of the rows of the row members of `p`, each as often as
`Room.rowMembers` counts it. -/
def ListsRep (P : Program) (A : Annotations) (k : Nat) (ap rw : List (alloc.vec.Vec Usize)) : Prop :=
  ap.length = k ∧ rw.length = k ∧
    ∀ p D, p < k → P.definitions[p]? = some D →
      idsAt ap p = (D.occs A p 0).filterMap appOf ∧
      (∀ g, cntIn (idsAt rw p) g = Room.rowMembers P p g) ∧
      (idsAt rw p).length ≤ D.members.length

theorem idsAt_push_lt (xs : List (alloc.vec.Vec Usize)) (v : alloc.vec.Vec Usize) (p : Nat)
    (h : p < xs.length) : idsAt (xs ++ [v]) p = idsAt xs p := by
  unfold idsAt
  rw [List.getElem?_append_left h]

theorem idsAt_push_eq (xs : List (alloc.vec.Vec Usize)) (v : alloc.vec.Vec Usize) :
    idsAt (xs ++ [v]) xs.length = ids v := by
  unfold idsAt
  simp

/-- Extract the application and row targets of each definition, retaining their multiplicities. -/
theorem definition_edges_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : BudgetInputs rp ra P A)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (hoccs : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx) :
    plan.room.definition_edges rp occs ⦃ r =>
        ListsRep P A P.definitions.length r.1.val r.2.val ⦄ := by
  have hrep : ProgramRep rp P := hin.1
  have hn : rp.definitions.val.length = P.definitions.length := hrep.1.length_eq
  unfold plan.room.definition_edges plan.room.definition_edges_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec (alloc.vec.Vec Usize) ×
      Usize) => P.definitions.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ P.definitions.length ∧ ListsRep P A q.2.2.val q.1.val q.2.1.val)
  · rintro ⟨ap, rw, p⟩ ⟨hp, hl⟩
    dsimp only at hp hl ⊢
    unfold plan.room.definition_edges_loop.body
    by_cases hpn : p < alloc.vec.Vec.len rp.definitions
    · have hpn' : p.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hpn, ↓reduceIte]
      have hD : P.definitions[p.val]? = some P.definitions[p.val] := List.getElem?_eq_getElem hpn'
      have hz : P.definitions.zipIdx[p.val]? = some (P.definitions[p.val], p.val) := by
        simp [hpn']
      obtain ⟨v, hv, hvr⟩ := forall₂_getElem?' hoccs hz
      rw [slice_at p hv]
      simp only [bind_ok]
      have hcap : ap.val.length < Usize.max := by
        have := rp.definitions.property; have := hl.1; scalar_tac
      have hcap' : rw.val.length < Usize.max := by
        have := rp.definitions.property; have := hl.2.1; scalar_tac
      step with applied_of_spec rp ra (alloc.vec.Vec.deref v) (P.definitions[p.val].occs A p.val 0)
        (by rw [deref_val]; exact hvr) as ⟨out, hout⟩
      step with alloc.vec.Vec.push_spec ap out hcap as ⟨ap1, hap1⟩
      step with row_members_spec rp P hrep p P.definitions[p.val] hD as ⟨rm, hrml, hrmc⟩
      step with alloc.vec.Vec.push_spec rw rm hcap' as ⟨rw1, hrw1⟩
      step as ⟨p1, hp1⟩
      obtain ⟨hal, hrl, hall⟩ := hl
      refine ⟨by omega, ⟨by rw [hap1]; simp; omega, by rw [hrw1]; simp; omega, ?_⟩, by omega⟩
      intro q D hq hqD
      rw [hap1, hrw1]
      by_cases hqp : q < p.val
      · rw [idsAt_push_lt _ _ _ (by omega), idsAt_push_lt _ _ _ (by omega)]
        exact hall q D hqp hqD
      · have hqe : q = p.val := by omega
        subst hqe
        rw [hD] at hqD
        cases hqD
        have e1 : p.val = ap.val.length := hal.symm
        have e2 : p.val = rw.val.length := hrl.symm
        refine ⟨?_, fun g => ?_, ?_⟩
        · conv => lhs; rw [e1]
          rw [idsAt_push_eq]; exact hout
        · conv => lhs; rw [e2]
          rw [idsAt_push_eq]; exact hrmc g
        · conv => lhs; rw [e2]
          rw [idsAt_push_eq]; simpa [ids] using hrml
    · have hpn' : ¬ p.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hpn, ↓reduceIte, spec_ok]
      have hpe : p.val = P.definitions.length := by omega
      rw [hpe] at hl
      exact hl
  · refine ⟨by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], fun q D hq => ?_⟩
    simp at hq

theorem mem_filterMap_appOf (l : List (Expr × Nat × Bool × Ann)) (g : Nat) :
    g ∈ l.filterMap appOf ↔ (l.any fun o => match o.1 with
      | .apply f _ _ => decide (f = g)
      | _ => false) = true := by
  simp only [List.mem_filterMap, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hxg⟩
    refine ⟨x, hx, ?_⟩
    unfold appOf at hxg
    split at hxg <;> simp_all
  · rintro ⟨x, hx, hxg⟩
    refine ⟨x, hx, ?_⟩
    unfold appOf
    split at hxg <;> simp_all

theorem cntIn_pos (l : List Nat) (g : Nat) : 0 < cntIn l g ↔ g ∈ l := by
  unfold cntIn
  rw [List.length_pos_iff_exists_mem]
  simp

/-- The lists of the Rust are those that `row_depths` reads. -/
theorem rhoLists_of (P : Program) (A : Annotations) (ap rw : List (alloc.vec.Vec Usize))
    (h : ListsRep P A P.definitions.length ap rw) : RhoLists P A ap rw := by
  refine ⟨h.1, fun p g hp => ?_⟩
  have hD : P.definitions[p]? = some P.definitions[p] := List.getElem?_eq_getElem hp
  obtain ⟨ha, hr, -⟩ := h.2.2 p _ hp hD
  rw [hD]
  simp only [Option.map_some, Option.getD_some]
  refine ⟨by rw [ha]; exact mem_filterMap_appOf _ g, ?_⟩
  rw [← hr g, cntIn_pos]

theorem length_filterMap_appOf (l : List (Expr × Nat × Bool × Ann)) :
    (l.filterMap appOf).length = (l.filter fun o => o.1 matches .apply _ _ _).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases x with ⟨e, rest⟩
    cases e <;> simp only [List.filterMap_cons, List.filter_cons, appOf] <;> simp [ih]

/-- The applications of a definition are the length of its list. -/
theorem appsOf_eq (P : Program) (A : Annotations) (ap rw : List (alloc.vec.Vec Usize))
    (h : ListsRep P A P.definitions.length ap rw) (p : Nat) (hp : p < P.definitions.length) :
    Room.appsOf P A p = (idsAt ap p).length := by
  have hD : P.definitions[p]? = some P.definitions[p] := List.getElem?_eq_getElem hp
  obtain ⟨ha, -, -⟩ := h.2.2 p _ hp hD
  unfold Room.appsOf
  rw [hD, ha, length_filterMap_appOf]
  rfl

theorem cntIn_eq_count (L : List Nat) (g : Nat) : cntIn L g = L.count g := by
  unfold cntIn
  rw [List.count_eq_length_filter]
  congr 1

open Classical in
/-- A list that holds each `g` as often as the members `m` with `R g m`, when each member has at most
one such `g`, has as many entries as there are members with some. -/
theorem length_of_counts {α : Type} (R : Nat → α → Prop) [∀ g m, Decidable (R g m)]
    (hR : ∀ m g g', R g m → R g' m → g = g') (M : List α) :
    ∀ L : List Nat, (∀ g, cntIn L g = (M.filter fun m => decide (R g m)).length) →
      L.length = (M.filter fun m => decide (∃ g, R g m)).length := by
  induction M with
  | nil =>
    intro L hL
    cases L with
    | nil => rfl
    | cons x L =>
      have := hL x
      simp [cntIn] at this
  | cons m M ih =>
    intro L hL
    by_cases hm : ∃ g, R g m
    · obtain ⟨g0, hg0⟩ := hm
      have hiff : ∀ g, R g m ↔ g = g0 := fun g =>
        ⟨fun h => hR m g g0 h hg0, fun h => h ▸ hg0⟩
      have hc0 : L.count g0 = (M.filter fun m => decide (R g0 m)).length + 1 := by
        rw [← cntIn_eq_count, hL g0, List.filter_cons]
        simp [hg0]
      have hmem : g0 ∈ L := by
        apply List.count_pos_iff.mp
        omega
      have hL' : ∀ g, cntIn (L.erase g0) g = (M.filter fun m => decide (R g m)).length := by
        intro g
        rw [cntIn_eq_count, List.count_erase, ← cntIn_eq_count, hL g, List.filter_cons]
        by_cases hg : g = g0
        · subst hg
          simp [hg0]
        · have hng : ¬ R g m := fun h => hg ((hiff g).mp h)
          have hb : (g0 == g) = false := by simp [Ne.symm hg]
          simp [hng, hb]
      have h1 := ih (L.erase g0) hL'
      have h2 := List.length_erase_of_mem hmem
      have hpos : 0 < L.length := List.length_pos_of_mem hmem
      rw [List.filter_cons]
      simp only [show ∃ g, R g m from ⟨g0, hg0⟩, decide_true, ↓reduceIte, List.length_cons]
      omega
    · have hL' : ∀ g, cntIn L g = (M.filter fun m => decide (R g m)).length := by
        intro g
        rw [hL g, List.filter_cons]
        have : ¬ R g m := fun h => hm ⟨g, h⟩
        simp [this]
      rw [ih L hL', List.filter_cons]
      simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem rowOf_unique (m : MemberDecl) (g g' : Nat) (h : RowOf m g) (h' : RowOf m g') : g = g' := by
  obtain ⟨-, h1⟩ := h
  obtain ⟨-, h2⟩ := h'
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;>
    simp only [Ty.list.injEq, Elem.inst.injEq, Elem.row.injEq, reduceCtorEq] at h2
  · exact Finset.singleton_injective h2
  · exact h2

/-- The given lists of rows of a definition are the length of its list. -/
theorem rowLists_eq (P : Program) (A : Annotations) (ap rw : List (alloc.vec.Vec Usize))
    (h : ListsRep P A P.definitions.length ap rw) (p : Nat) (hp : p < P.definitions.length) :
    Room.rowLists P p = (idsAt rw p).length := by
  classical
  have hD : P.definitions[p]? = some P.definitions[p] := List.getElem?_eq_getElem hp
  obtain ⟨-, hc, -⟩ := h.2.2 p _ hp hD
  have hc' : ∀ g, cntIn (idsAt rw p) g =
      (P.definitions[p].members.filter fun m => decide (RowOf m g)).length := by
    intro g
    rw [hc g]
    unfold Room.rowMembers
    rw [hD]
    dsimp only
    congr 1
    apply List.filter_congr
    intro m _
    rw [decide_eq_decide]
    exact Iff.rfl
  have := length_of_counts (fun g m => RowOf m g) (fun m g g' h h' => rowOf_unique m g g' h h')
    P.definitions[p].members (idsAt rw p) hc'
  unfold Room.rowLists
  rw [hD, this]
  dsimp only
  congr 1

end Lemma.Link.RoomQ
