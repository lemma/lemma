module
public import Proofs.Reasons.RankingChildren

/-! The queue of the walk of `rank_paths` (`engine/src/core/plan/ranking_reasons.rs`): it starts with the root,
a step appends the children of the position at `next`, and it is no longer than the tree of the shape
of the root. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

open Classical

/-- The children of a position, in the order of their parts. -/
noncomputable def rkKidList (P : Program) (p : RPos) : List RPos :=
  (rkKids P p p.e.parts.length).map (·.2)

/-- What a position that the walk reaches is: a scope that is well formed, and a tree of the shape of
its expression. -/
def RItemOk (P : Program) (q : RPos) : Prop := Scope.WF P q.Γ ∧ Ann.Fits q.t q.e

theorem mem_rkKids {P : Program} {p : RPos} {n : Nat} {i : Nat} {q : RPos} :
    (i, q) ∈ rkKids P p n ↔ i < n ∧ rkKid P p i = some q := by
  unfold rkKids
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, h⟩
    cases hk : rkKid P p j with
    | none => simp [hk] at h
    | some q' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hj, hk⟩
  · rintro ⟨hi, hk⟩
    exact ⟨i, hi, by simp [hk]⟩

theorem mem_rkKidList {P : Program} {p q : RPos} :
    q ∈ rkKidList P p ↔ ∃ i, rkKid P p i = some q := by
  unfold rkKidList
  constructor
  · intro h
    obtain ⟨⟨i, q'⟩, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨i, (mem_rkKids.mp hm).2⟩
  · rintro ⟨i, hk⟩
    have hlt : i < p.e.parts.length := by
      unfold rkKid at hk
      rcases hpe : p.e.parts[i]? with _ | e'
      · rw [hpe] at hk; simp at hk
      · exact (List.getElem?_eq_some_iff.mp hpe).1
    exact List.mem_map.mpr ⟨(i, q), mem_rkKids.mpr ⟨hlt, hk⟩, rfl⟩

theorem rkKids_sorted (P : Program) (p : RPos) (n : Nat) :
    (rkKids P p n).Pairwise (fun a b => a.1 < b.1) := by
  induction n with
  | zero => simp [rkKids]
  | succ n ih =>
    rw [rkKids_succ, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · cases (rkKid P p n).map (n, ·) <;> simp
    · intro a ha b hb
      cases hk : rkKid P p n with
      | none => simp [hk] at hb
      | some q =>
        simp only [hk, Option.map_some, Option.toList_some, List.mem_singleton] at hb
        subst hb
        obtain ⟨a1, a2⟩ := a
        have := (mem_rkKids.mp ha).1
        exact this

/-- A tree of the shape of an expression is as large as the trees of its parts and one. -/
theorem rkKidList_size {P : Program} {p : RPos} (hf : Ann.Fits p.t p.e) :
    ((rkKidList P p).map (·.t.size)).sum + 1 ≤ p.t.size := by
  have hl := (Lemma.Ir.fits_parts hf).1
  have key : ∀ n : Nat, ((rkKids P p n).map (fun x => x.2.t.size)).sum ≤
      ((List.range n).map fun i => (p.t.parts.getD i default).size).sum := by
    intro n
    induction n with
    | zero => simp [rkKids]
    | succ n ih =>
      rw [rkKids_succ, List.map_append, List.sum_append, List.range_succ,
        List.map_append, List.sum_append]
      cases hk : rkKid P p n with
      | none =>
        simp only [Option.map_none, Option.toList_none, List.map_nil, List.sum_nil, add_zero]
        have : 0 ≤ ([(p.t.parts.getD n default).size]).sum := Nat.zero_le _
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this ⊢
        omega
      | some q =>
        simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        have : q.t = p.t.parts.getD n default := by
          unfold rkKid at hk
          rcases hpe : p.e.parts[n]? with _ | e'
          · rw [hpe] at hk; simp at hk
          rcases hpa : p.a.parts[n]? with _ | a'
          · rw [hpe, hpa] at hk; simp at hk
          rw [hpe, hpa] at hk
          simp only at hk
          rcases hb : p.e.bodyOp? with _ | ⟨l, b⟩
          · rw [hb] at hk; simp only [Option.some.injEq] at hk; subst hk; rfl
          · rw [hb] at hk
            simp only at hk
            by_cases hi : n = 1
            · subst hi
              simp only [↓reduceIte] at hk
              rcases hE : leastElemOf P p.Γ l with _ | E
              · rw [hE] at hk; simp at hk
              rcases hal : p.a.parts[0]? with _ | al
              · rw [hE, hal] at hk; simp at hk
              rw [hE, hal] at hk
              simp only [Option.some.injEq] at hk; subst hk; rfl
            · simp only [hi, ↓reduceIte, Option.some.injEq] at hk; subst hk; rfl
        rw [this]
        omega
  have h1 := key p.e.parts.length
  have h2 : ((List.range p.e.parts.length).map fun i => (p.t.parts.getD i default).size).sum =
      (p.t.parts.map Ann.size).sum := by
    rw [← hl]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at h1 h2 ⊢
      have : p.t.parts.getD i default = p.t.parts[i] := by simp [List.getD_eq_getElem?_getD, h1]
      rw [this]
  have h3 := rk_parts_size_le p.t
  have e : (rkKidList P p).map (·.t.size) = (rkKids P p p.e.parts.length).map (fun x => x.2.t.size) := by
    unfold rkKidList; rw [List.map_map]; rfl
  rw [e]
  omega

theorem rkKidList_length_le {P : Program} {p : RPos} (hf : Ann.Fits p.t p.e) :
    (rkKidList P p).length + 1 ≤ p.t.size := by
  have h1 : ∀ l : List RPos, (∀ x ∈ l, 1 ≤ x.t.size) → l.length ≤ (l.map (·.t.size)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have := h a List.mem_cons_self
      have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have h2 := h1 (rkKidList P p) (fun x _ => Lemma.Ir.Typing.Ann.size_pos x.t)
  have := rkKidList_size (P := P) hf
  omega

theorem rkKidList_paths {P : Program} {p : RPos} (hΓ : Scope.WF P p.Γ) (hf : Ann.Fits p.t p.e) :
    (rkKidList P p).Pairwise (fun a b => a.path ≠ b.path) := by
  unfold rkKidList
  rw [List.pairwise_map]
  refine (rkKids_sorted P p _).imp_of_mem (fun {a b} ha hb hab h' => ?_)
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  have hx := (mem_rkKids.mp ha).2
  have hy := (mem_rkKids.mp hb).2
  have h1 := (rkKid_inv hΓ hf hx).1
  have h2 := (rkKid_inv hΓ hf hy).1
  simp only at h' hab
  rw [h1, h2] at h'
  have := List.append_cancel_left h'
  simp at this
  omega

/-- What the queue of the walk is after `next` positions are done: the root, and the children of the
done ones, each at its path, the paths distinct, and the trees of the shape of the positions not done
no larger than what the root has left. -/
structure RBInv (P : Program) (root : RPos) (L : List RPos) (next : Nat) : Prop where
  eq : L = root :: (L.take next).flatMap (rkKidList P)
  le : next ≤ L.length
  size : next + ((L.drop next).map (·.t.size)).sum ≤ root.t.size
  paths : L.Pairwise (fun a b => a.path ≠ b.path)
  rootp : root.path = []
  ok : ∀ x ∈ L, RItemOk P x

theorem rbinv_init (P : Program) (root : RPos) (h : RItemOk P root) (hp : root.path = []) :
    RBInv P root [root] 0 :=
  ⟨by simp, by simp, by simp, by simp, hp, by simpa using h⟩

theorem rbinv_step {P : Program} {root : RPos} {L : List RPos} {next : Nat}
    (h : RBInv P root L next) {it : RPos} (hit : L[next]? = some it) :
    RBInv P root (L ++ rkKidList P it) (next + 1) := by
  have hnext : next < L.length := (List.getElem?_eq_some_iff.mp hit).1
  have hdrop : L.drop next = it :: L.drop (next + 1) := by
    rw [List.drop_eq_getElem_cons hnext]
    have : L[next] = it := (List.getElem?_eq_some_iff.mp hit).2
    rw [this]
  have htake : L.take (next + 1) = L.take next ++ [it] := by
    rw [List.take_add_one, hit]; rfl
  have htake' : (L ++ rkKidList P it).take (next + 1) = L.take (next + 1) :=
    List.take_append_of_le_length (by omega)
  have hitL : it ∈ L := List.mem_of_getElem? hit
  have hitok := h.ok it hitL
  refine ⟨?_, ?_, ?_, ?_, h.rootp, ?_⟩
  · rw [htake', htake, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    conv_lhs => rw [h.eq]
    simp only [List.cons_append]
  · simp only [List.length_append]; omega
  · have hdrop2 : (L ++ rkKidList P it).drop (next + 1) =
        L.drop (next + 1) ++ rkKidList P it :=
      List.drop_append_of_le_length (by omega)
    rw [hdrop2, List.map_append, List.sum_append]
    have h1 := h.size
    rw [hdrop] at h1
    simp only [List.map_cons, List.sum_cons] at h1
    have h2 := rkKidList_size (P := P) hitok.2
    omega
  · rw [List.pairwise_append]
    refine ⟨h.paths, rkKidList_paths hitok.1 hitok.2, fun a ha b hb hab => ?_⟩
    obtain ⟨i, hk⟩ := mem_rkKidList.mp hb
    have hbp := (rkKid_inv hitok.1 hitok.2 hk).1
    have haeq := h.eq
    have ha' : a ∈ (L.take next).flatMap (rkKidList P) ∨ a = root := by
      conv at ha => rw [haeq]
      rcases List.mem_cons.mp ha with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    rcases ha' with ha' | rfl
    · obtain ⟨a', ha'mem, ha'kid⟩ := List.mem_flatMap.mp ha'
      obtain ⟨j, hj⟩ := mem_rkKidList.mp ha'kid
      have hapk := (rkKid_inv (h.ok a' (List.mem_of_mem_take ha'mem)).1
        (h.ok a' (List.mem_of_mem_take ha'mem)).2 hj).1
      rw [hapk, hbp] at hab
      have h1 := List.append_inj' hab (by simp)
      have hpa : a'.path = it.path := h1.1
      have hP : (L.take next ++ it :: L.drop (next + 1)).Pairwise (fun a b => a.path ≠ b.path) := by
        rw [← hdrop, List.take_append_drop]; exact h.paths
      exact (List.pairwise_append.mp hP).2.2 a' ha'mem it List.mem_cons_self hpa
    · rw [hbp, h.rootp] at hab
      simp at hab
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.ok x hx
    · obtain ⟨i, hk⟩ := mem_rkKidList.mp hx
      have := rkKid_inv hitok.1 hitok.2 hk
      exact ⟨this.2.2.1, this.2.1⟩

theorem rbinv_room {P : Program} {root : RPos} {L : List RPos} {next : Nat}
    (h : RBInv P root L next) {it : RPos} (hit : L[next]? = some it) :
    L.length + (rkKidList P it).length ≤ root.t.size := by
  have hnext : next < L.length := (List.getElem?_eq_some_iff.mp hit).1
  have hdrop : L.drop next = it :: L.drop (next + 1) := by
    rw [List.drop_eq_getElem_cons hnext]
    have : L[next] = it := (List.getElem?_eq_some_iff.mp hit).2
    rw [this]
  have hitok := h.ok it (List.mem_of_getElem? hit)
  have h1 := h.size
  rw [hdrop] at h1
  simp only [List.map_cons, List.sum_cons] at h1
  have h2 : (L.drop (next + 1)).length ≤ ((L.drop (next + 1)).map (·.t.size)).sum := by
    have key : ∀ l : List RPos, l.length ≤ (l.map (·.t.size)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        have := Lemma.Ir.Typing.Ann.size_pos a.t
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    exact key _
  simp only [List.length_drop] at h2
  have h3 := rkKidList_length_le hitok.2 (P := P)
  omega

theorem rbinv_length {P : Program} {root : RPos} {L : List RPos}
    (h : RBInv P root L L.length) : L.length ≤ root.t.size := by
  have h1 := h.size
  simp only [List.drop_length, List.map_nil, List.sum_nil] at h1
  omega

/-- The position `q` is reached from `root` through the children. -/
inductive RReach (P : Program) (root : RPos) : RPos → Prop where
  | root : RReach P root root
  | kid {p q : RPos} : RReach P root p → q ∈ rkKidList P p → RReach P root q

theorem RReach.ok {P : Program} {root q : RPos} (hr : RItemOk P root) (h : RReach P root q) :
    RItemOk P q ∧ ∃ ns, q.path = root.path ++ ns := by
  induction h with
  | root => exact ⟨hr, [], by simp⟩
  | @kid p q _ hk ih =>
    obtain ⟨hok, ns, hns⟩ := ih
    obtain ⟨i, hi⟩ := mem_rkKidList.mp hk
    have := rkKid_inv hok.1 hok.2 hi
    exact ⟨⟨this.2.2.1, this.2.1⟩, ns ++ [i], by rw [this.1, hns]; simp⟩

theorem RReach.within {P : Program} {root q : RPos} (hr : RItemOk P root) {S : Nat}
    (hw : root.Within S) (h : RReach P root q) : q.Within S := by
  induction h with
  | root => exact hw
  | @kid p q hp hk ih =>
    obtain ⟨i, hi⟩ := mem_rkKidList.mp hk
    have hok := (RReach.ok hr hp).1
    exact (rkKid_inv hok.1 hok.2 hi).2.2.2.2 S ih

/-- Every position of a queue is reached. -/
theorem rbinv_sound {P : Program} {root : RPos} {L : List RPos} {next : Nat}
    (h : RBInv P root L next) : ∀ x ∈ L, RReach P root x := by
  have hM : ∀ x ∈ L, x.t.size ≤ (L.map (·.t.size)).sum := fun x hx =>
    List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
  suffices key : ∀ n, ∀ x ∈ L, (L.map (·.t.size)).sum - x.t.size = n → RReach P root x from
    fun x hx => key _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    have hL := h.eq
    have hx' : x ∈ root :: (L.take next).flatMap (rkKidList P) := by
      rw [← hL]; exact hx
    rcases List.mem_cons.mp hx' with rfl | hx2
    · exact RReach.root
    · obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx2
      have hyL : y ∈ L := List.mem_of_mem_take hy
      have hyok := h.ok y hyL
      have hlt := rkKidList_size (P := P) hyok.2
      have hxs : x.t.size ≤ ((rkKidList P y).map (·.t.size)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨x, hxy, rfl⟩)
      have := hM y hyL
      have hr := ih ((L.map (·.t.size)).sum - y.t.size) (by omega) y hyL rfl
      exact RReach.kid hr hxy

theorem rbinv_closed {P : Program} {root : RPos} {L : List RPos}
    (h : RBInv P root L L.length) {q : RPos} (hr : RReach P root q) : q ∈ L := by
  have heq := h.eq
  rw [List.take_length] at heq
  induction hr with
  | root => rw [heq]; exact List.mem_cons_self
  | @kid p q hr hk ih =>
    rw [heq]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, ih, hk⟩)

end Lemma.Link
