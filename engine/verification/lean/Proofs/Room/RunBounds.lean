module
public import Specification.Ir.Room
public import Proofs.TypeSound.P_OccB

/-! Program-specific shape and list limits for the total evaluation and its explanation. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link.RoomQ

/-- A shaped annotation has one child per operand, so the lengths visited by the occurrence
walk account for the entire annotation, including parts of a body operator. -/
theorem within_of_occ_lengths {limit : Nat} {n F : Nat} {b : Bool} {a : Ann} {e : Expr}
    (hn : SizeOf.sizeOf e < n) (hf : Ann.Fits a e)
    (hl : ∀ x ∈ Expr.occFuel n F b a e, x.2.2.2.length ≤ limit) : Ann.Within limit a := by
  induction n generalizing F b a e with
  | zero => omega
  | succ n ih =>
    rw [Expr.occFuel_succ] at hl
    refine .node (hl _ List.mem_cons_self) ?_
    intro p hp
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
    cases hf with
    | node he hps =>
      have hei : i < e.parts.length := he ▸ (List.getElem?_eq_some_iff.mp hi).1
      have hei' := List.getElem?_eq_getElem hei
      have hpe : (p, e.parts[i]) ∈ a.parts.zip e.parts :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hi, hei'⟩)
      have hep : (e.parts[i], p) ∈ e.parts.zip a.parts :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hei', hi⟩)
      obtain ⟨c, hc, hce, hca⟩ := Expr.children_cover (F := F) (b := b) hep
      have hfc : Ann.Fits c.2.1 c.1 := by rw [hce, hca]; exact hps _ hpe
      have hcn : SizeOf.sizeOf c.1 < n := by have := Expr.children_size hc; omega
      change c.2.1 = p at hca
      rw [← hca]
      exact ih (F := c.2.2.1) (b := c.2.2.2) hcn hfc fun x hx =>
        hl x (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hx⟩))

theorem root_lists_of_occ_lengths {P : Program} {A : Annotations} {limit : Nat}
    (hs : Shaped P A)
    (hl : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ x ∈ D.occs A d 0, x.2.2.2.length ≤ limit) :
    ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ r ∈ D.roots A d, Ann.Within limit r.2 := by
  intro d D hD r hr
  apply within_of_occ_lengths (n := SizeOf.sizeOf r.1 + 1) (F := 0) (b := false)
    (by omega) (hs d D hD r hr)
  exact fun x hx => hl d D hD x (List.mem_flatMap.mpr ⟨r, hr, hx⟩)

open Room in
theorem occFuel_mem_occEF (P : Program) (A : Annotations) (N : Nat)
    {k F : Nat} {b : Bool} {a : Ann} {e : Expr} {x : Expr × Nat × Bool × Ann}
    (E : Room.Env) (hx : x ∈ Expr.occFuel k F b a e) :
    ∃ E', (E', x.1, x.2.2.2) ∈ occEF P A N k E e a := by
  induction k generalizing F b a e E with
  | zero => simp [Expr.occFuel] at hx
  | succ k ih =>
    rw [Expr.occFuel_succ] at hx
    rw [occEF]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨E, List.mem_cons_self⟩
    obtain ⟨c, hc, hcx⟩ := List.mem_flatMap.mp hx
    have hp := Expr.children_part hc
    split
    · split
      · rename_i l body al ab he ha
        rw [he, ha] at hp
        simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨E', hm⟩ := ih E hcx
          exact ⟨E', List.mem_cons_of_mem _ (List.mem_append_left _ hm)⟩
        · obtain ⟨E', hm⟩ := ih (E.push (cnt P A N E l al)) hcx
          exact ⟨E', List.mem_cons_of_mem _ (List.mem_append_right _ hm)⟩
      · obtain ⟨E', hm⟩ := ih E hcx
        exact ⟨E', List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hp, hm⟩)⟩
    · obtain ⟨E', hm⟩ := ih E hcx
      exact ⟨E', List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hp, hm⟩)⟩

open Room in
theorem rootListsWithin_Lmax (P : Program) (A : Annotations) (N : Nat) (hs : Shaped P A) :
    ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ r ∈ D.roots A d,
      Ann.Within (Lmax P A N) r.2 := by
  apply root_lists_of_occ_lengths hs
  intro d D hD x hx
  obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hx
  obtain ⟨E, he⟩ := occFuel_mem_occEF P A N (rootEnv P A N d) hxr
  have hm : (d, E, x.1, x.2.2.2) ∈ allOcc P A N :=
    List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hD,
      List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨_, he, rfl⟩⟩⟩
  have hm' : len x.2.2.2 ∈ (allOcc P A N).map (fun o => len o.2.2.2) :=
    List.mem_map.mpr ⟨_, hm, rfl⟩
  apply Nat.le_trans (Nat.le_succ x.2.2.2.length)
  change len x.2.2.2 ≤ ((allOcc P A N).map fun o => len o.2.2.2).foldr max 0
  generalize (allOcc P A N).map (fun o => len o.2.2.2) = ns at *
  induction ns with
  | nil => simp at hm'
  | cons n ns ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hm' with h | h
    · exact h ▸ le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

end Lemma.Link.RoomQ
