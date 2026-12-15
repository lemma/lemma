module
public import Proofs.Reasons.TypingWalkKids

/-! The items that the walk reaches: the items at the paths from the root through the children, the
facts that hold of each (`TItemOk`), and the walks of the typing and of the names that lead to them. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

open Classical

/-- The item `it` is at the path `ns` from `root`, through the children. -/
inductive TReach (P : Program) (root : TItem) : List Nat → TItem → Prop where
  | root : TReach P root [] root
  | kid {ns : List Nat} {it : TItem} {i : Nat} {k : TItem} :
      TReach P root ns it → (i, k) ∈ it.kids P → TReach P root (ns ++ [i]) k

theorem TReach.append {P : Program} {r1 r2 : TItem} {ns1 ns2 : List Nat} {k : TItem}
    (hr : TReach P r1 ns1 r2) (h : TReach P r2 ns2 k) :
    TReach P r1 (ns1 ++ ns2) k := by
  induction h with
  | root => simpa using hr
  | kid _ hk ih =>
    have := TReach.kid ih hk
    simpa [List.append_assoc] using this

theorem fits_idx {a : Ann} {e : Expr} (h : Ann.Fits a e) {i : Nat} {p : Expr}
    (hp : e.parts[i]? = some p) : ∃ a', a.parts[i]? = some a' ∧ Ann.Fits a' p := by
  cases h with
  | node hl h =>
    have hi : i < e.parts.length := (List.getElem?_eq_some_iff.mp hp).1
    have hi' : i < a.parts.length := by omega
    refine ⟨a.parts[i], List.getElem?_eq_getElem hi', h (a.parts[i], p) ?_⟩
    apply List.mem_iff_getElem?.mpr
    exact ⟨i, List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hi', hp⟩⟩

theorem fits_kid {P : Program} {it : TItem} (hf : Ann.Fits it.a it.e) {i : Nat} {k : TItem}
    (hk : (i, k) ∈ it.kids P) : Ann.Fits k.a k.e := by
  obtain ⟨p, a', Γ', h1, h2, -, -, rfl⟩ := (kids_mem P it i k).mp hk
  obtain ⟨a'', h3, h4⟩ := fits_idx hf h1
  rw [h2] at h3
  cases h3
  exact h4

theorem kid_size_lt {P : Program} {it : TItem} {i : Nat} {k : TItem} (hk : (i, k) ∈ it.kids P) :
    k.a.size + 1 ≤ it.a.size := by
  have h1 := kids_size P it
  have h2 : k.a.size ≤ ((it.kids P).map fun k => k.2.a.size).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨(i, k), hk, rfl⟩)
  omega

theorem tReach_ok {P : Program} {root : TItem} (hr : TRootOk P root) {ns : List Nat} {it : TItem}
    (h : TReach P root ns it) : TItemOk P root (it, ns) := by
  induction h with
  | root =>
    obtain ⟨h1, h2, h3, h4⟩ := hr
    refine ⟨h1, rfl, by simp [h2], by simp, h3, h4, rfl⟩
  | @kid ns it i k hreach hk ih =>
    obtain ⟨hwf, hdef, hbl, hlen, hfit, hnh, hfol⟩ := ih
    obtain ⟨p, a', Γ', h1, h2, h3, hh, rfl⟩ := (kids_mem P it i k).mp hk
    have hts : P.TypeStep it.Γ it.e i Γ' p := (typeStep_iff _ _ _ _ _ _).mpr ⟨h1, h3⟩
    have hwf' : Scope.WF P Γ' :=
      Scoped.type_walk_wf [i] it.Γ it.e Γ' p ⟨Γ', p, hts, rfl, rfl⟩ hwf
    have hlt := kid_size_lt hk
    have hcs : Γ'.definition = it.Γ.definition ∧ Γ'.binders.length ≤ it.Γ.binders.length + 1 := by
      unfold childScope at h3
      rcases hb : it.e.bodyOp? with _ | ⟨l, b⟩
      · simp only [hb, Option.some.injEq] at h3
        subst h3; simp
      · simp only [hb] at h3
        by_cases hi : i = 1
        · simp only [hi, ite_true] at h3
          by_cases hex : ∃ E, Typed.LeastElem P it.Γ l E
          · simp only [hex, ↓reduceDIte, Option.some.injEq] at h3
            subst h3; simp [Scope.push]
          · simp only [hex, ↓reduceDIte] at h3
            cases h3
        · simp only [hi, ite_false, Option.some.injEq] at h3
          subst h3; simp
    obtain ⟨hcs1, hcs2⟩ := hcs
    dsimp only at hbl hlen hlt hdef
    refine ⟨hwf', by simp only []; rw [← hdef]; exact hcs1, ?_, ?_, fits_kid hfit hk, hh, ?_⟩
    · dsimp only; simp only [List.length_append, List.length_singleton]; omega
    · dsimp only; simp only [List.length_append, List.length_singleton]; omega
    · simp only [SC.follow_append, hfol, Option.bind_some, SC.follow, SC.annKids, h2,
        Option.bind_some]

/-- Every item of a queue is reached. -/
theorem tbinv_sound {P : Program} {root : TItem} {L : List (TItem × List Nat)} {next : Nat}
    (h : TBInv P root L next) : ∀ x ∈ L, TReach P root x.2 x.1 := by
  have hM : ∀ x ∈ L, x.1.a.size ≤ (L.map fun y => y.1.a.size).sum := fun x hx =>
    List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
  suffices key : ∀ n, ∀ x ∈ L, (L.map fun y => y.1.a.size).sum - x.1.a.size = n →
      TReach P root x.2 x.1 from fun x hx => key _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    have hL := h.eq
    have hx' : x ∈ (root, ([] : List Nat)) :: (L.take next).flatMap (TItem.kidItems P) := by
      rw [← hL]; exact hx
    rcases List.mem_cons.mp hx' with rfl | hx2
    · exact TReach.root
    · obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx2
      have hyL : y ∈ L := List.mem_of_mem_take hy
      unfold TItem.kidItems at hxy
      obtain ⟨⟨i, k⟩, hk, rfl⟩ := List.mem_map.mp hxy
      have hlt := kid_size_lt hk
      have := hM y hyL
      have hr := ih ((L.map fun y => y.1.a.size).sum - y.1.a.size) (by simp only at hn ⊢; omega) y hyL rfl
      exact TReach.kid hr hk

theorem tbinv_closed {P : Program} {root : TItem} {L : List (TItem × List Nat)}
    (h : TBInv P root L L.length) {ns : List Nat} {it : TItem} (hr : TReach P root ns it) :
    (it, ns) ∈ L := by
  have heq := h.eq
  rw [List.take_length] at heq
  induction hr with
  | root => rw [heq]; exact List.mem_cons_self
  | @kid ns it i k hr hk ih =>
    rw [heq]
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(it, ns), ih, ?_⟩)
    unfold TItem.kidItems
    exact List.mem_map.mpr ⟨(i, k), hk, rfl⟩

end Lemma.Link
