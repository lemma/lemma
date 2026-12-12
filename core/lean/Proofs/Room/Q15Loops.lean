module
public import Proofs.Room.Q14Kids
import all Aeneas.Data.List.List

/-! `plan::room` (`query_room`), the small loops of `walk_root`: the abstract frames times the
positions of an operand (`loop0`), the abstract frames restored (`loop1`), the abstract places
(`loop3`, `loop5`), and the loop of the counts of the parts when the operand of the body is not
pushed (`loop4`, the same as `loop2`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

theorem loop4_eq (an : ir.annotations.Annotations) (nodes : alloc.vec.Vec ir.program.Node)
    (v : alloc.vec.Vec Usize) (v1 : alloc.vec.Vec ir.program.Definition)
    (v2 : alloc.vec.Vec ir.program.MeasureDecl) (i : Usize) (an1 : ir.annotations.Annotations)
    (i1 : U128) (d : Usize) (s s1 s2 : Slice (alloc.vec.Vec (Usize × plan.room.Cnt)))
    (ops_w ops_c vals_w vals_c : alloc.vec.Vec plan.room.Cnt) (i2 i3 : Usize)
    (node : ir.program.Node) (a : plan.AnnRef) (parts : alloc.vec.Vec Usize) (ph : Bool)
    (kw kc : alloc.vec.Vec plan.room.Cnt) (i4 : Usize) :
    plan.room.walk_root_loop0_loop4 an nodes v v1 v2 i an1 i1 d s s1 s2 ops_w ops_c vals_w vals_c
      i2 i3 node a parts ph kw kc i4 =
    plan.room.walk_root_loop0_loop2 zeroC an nodes v v1 v2 i an1 i1 d s s1 s2 ops_w ops_c vals_w
      vals_c i2 i3 node a parts ph kw kc i4 := by
  have hb : ∀ q : alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Cnt × Usize,
      plan.room.walk_root_loop0_loop4.body an nodes v v1 v2 i an1 i1 d s s1 s2 ops_w ops_c
        vals_w vals_c i2 i3 node a parts ph q.1 q.2.1 q.2.2 =
      plan.room.walk_root_loop0_loop2.body zeroC an nodes v v1 v2 i an1 i1 d s s1 s2 ops_w ops_c
        vals_w vals_c i2 i3 node a parts ph q.1 q.2.1 q.2.2 := by
    intro q
    unfold plan.room.walk_root_loop0_loop4.body plan.room.walk_root_loop0_loop2.body
    simp only [plan.room.cnt_zero, bind_ok, zeroC]
  unfold plan.room.walk_root_loop0_loop4 plan.room.walk_root_loop0_loop2
  congr 1
  funext q
  obtain ⟨kw1, kc1, i5⟩ := q
  exact hb (kw1, kc1, i5)

theorem abs_clone (x : plan.room.Abs) : plan.room.Abs.Insts.CoreCloneClone.clone x = ok x := rfl
theorem occ_clone (x : plan.occurrences.Occurrence) :
    plan.occurrences.Occurrence.Insts.CoreCloneClone.clone x = ok x := rfl

theorem extend_abs_spec (v : alloc.vec.Vec plan.room.Abs) (s : Slice plan.room.Abs)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice plan.room.Abs.Insts.CoreCloneClone v s ⦃ r =>
      r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have hl : v.length + s.length ≤ Usize.max := by simpa using h
  simp only [hl, ↓reduceDIte]
  have hc := List.clone_spec (clone := plan.room.Abs.Insts.CoreCloneClone.clone) (l := s.val)
    (fun x _ => abs_clone x)
  refine spec_bind hc ?_
  intro s' hs'
  simp [hs'.1]

theorem extend_occ_spec (v : alloc.vec.Vec plan.occurrences.Occurrence)
    (s : Slice plan.occurrences.Occurrence) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice plan.occurrences.Occurrence.Insts.CoreCloneClone v s ⦃ r =>
      r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have hl : v.length + s.length ≤ Usize.max := by simpa using h
  simp only [hl, ↓reduceDIte]
  have hc := List.clone_spec (clone := plan.occurrences.Occurrence.Insts.CoreCloneClone.clone)
    (l := s.val) (fun x _ => occ_clone x)
  refine spec_bind hc ?_
  intro s' hs'
  simp [hs'.1]

/-- The Rust abstract frame stands for one of the Lean. -/
def AbsR (r : plan.room.Abs) (x : Abs) : Prop := r.a.val = cl x.a ∧ r.t.val = cl x.t

theorem absRep_iff (abs : List plan.room.Abs) (xs : List Abs) :
    AbsRep abs xs ↔ List.Forall₂ AbsR abs xs.reverse := Iff.rfl

/-- The abstract frames times `m`. -/
def absMul (M : Nat) (xs : List Abs) : List Abs :=
  xs.map fun x => (⟨x.a * M, x.t * M⟩ : Abs)

theorem forall₂_of_get {α β : Type} {R : α → β → Prop} (l : List α) (l' : List β)
    (hl : l.length = l'.length) (h : ∀ i (h1 : i < l.length) (h2 : i < l'.length), R l[i] l'[i]) :
    List.Forall₂ R l l' :=
  List.forall₂_iff_get.mpr ⟨hl, fun i h1 h2 => h i h1 h2⟩

theorem get_of_forall₂ {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ i (h1 : i < l.length) (h2 : i < l'.length), R l[i] l'[i] :=
  fun i h1 h2 => (List.forall₂_iff_get.mp h).2 i h1 h2

/-- `loop0`: each abstract frame times `m`. -/
theorem abs_mul_spec (abs : alloc.vec.Vec plan.room.Abs) (xs : List Abs) (h : AbsRep abs.val xs)
    (m : U128) (M : Nat) (hm : m.val = cl M) :
    plan.room.walk_root_loop0_loop0 abs m 0#usize ⦃ r => AbsRep r.val (absMul M xs) ⦄ := by
  have hlen : abs.val.length = xs.length := by simpa using h.length_eq
  have hg := get_of_forall₂ h
  unfold plan.room.walk_root_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.room.Abs × Usize) => abs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ abs.val.length ∧ q.1.val.length = abs.val.length ∧
      (∀ i (h1 : i < q.1.val.length) (h2 : i < xs.reverse.length), i < q.2.val →
        AbsR q.1.val[i] ⟨xs.reverse[i].a * M, xs.reverse[i].t * M⟩) ∧
      (∀ i (h1 : i < q.1.val.length) (h2 : i < abs.val.length), q.2.val ≤ i →
        q.1.val[i] = abs.val[i]))
  · rintro ⟨u, j⟩ ⟨hj, hul, hlo, hhi⟩
    dsimp only at hj hul hlo hhi ⊢
    unfold plan.room.walk_root_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len u
    · have hlt' : j.val < u.val.length := (vec_len_lt u j).mp hlt
      simp only [hlt, ↓reduceIte]
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx j (List.getElem?_eq_getElem hlt')]
      simp only [bind_ok]
      have hx := hg j.val (by omega) (by simp; omega)
      have hu : u.val[j.val] = abs.val[j.val] := hhi j.val hlt' (by omega) (le_refl _)
      step with sat_mul_cl (u.val[j.val]).a m _ _ (by rw [hu]; exact hx.1) hm as ⟨i1, hi1⟩
      step with sat_mul_cl (u.val[j.val]).t m _ _ (by rw [hu]; exact hx.2) hm as ⟨i2, hi2⟩
      simp only [vec_idx_mut j (List.getElem?_eq_getElem hlt'), bind_ok]
      have hj1 : j.val + 1 ≤ Usize.max := by
        have := u.property; scalar_tac
      step as ⟨j1, hj1'⟩
      refine ⟨by omega, by simp [hul], fun i h1 h2 hi => ?_, fun i h1 h2 hi => ?_, by omega⟩
      · simp only [alloc.vec.Vec.set_val_eq, List.getElem_set] at h1 ⊢
        split
        · rename_i heq; subst heq; exact ⟨hi1, hi2⟩
        · exact hlo i (by simpa using h1) h2 (by omega)
      · simp only [alloc.vec.Vec.set_val_eq, List.getElem_set] at h1 ⊢
        split
        · omega
        · exact hhi i (by simpa using h1) h2 (by omega)
    · have hge : ¬ j.val < u.val.length := fun h => hlt ((vec_len_lt u j).mpr h)
      simp only [hlt, ↓reduceIte, spec_ok]
      unfold AbsRep absMul
      rw [← List.map_reverse]
      apply forall₂_of_get _ _ (by simp [hul, hlen])
      intro i h1 h2
      simp only [List.getElem_map]
      exact hlo i h1 (by simpa using h2) (by omega)
  · refine ⟨by simp, rfl, fun i _ _ hi => absurd hi (by simp), fun i h1 h2 _ => rfl⟩

/-- `loop1`: the first `k` abstract frames from `saved` at `i`. -/
theorem abs_restore_spec (abs saved : alloc.vec.Vec plan.room.Abs) (i k : Usize)
    (hk : k.val ≤ abs.val.length) (hik : i.val + k.val ≤ saved.val.length) :
    plan.room.walk_root_loop0_loop1 abs saved i k 0#usize ⦃ r =>
      r.val.length = abs.val.length ∧ r.val.take k.val = (saved.val.drop i.val).take k.val ⦄ := by
  unfold plan.room.walk_root_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.room.Abs × Usize) => k.val - q.2.val)
    (inv := fun q => q.2.val ≤ k.val ∧ q.1.val.length = abs.val.length ∧
      ∀ j (h1 : j < q.1.val.length) (h2 : i.val + j < saved.val.length), j < q.2.val →
        q.1.val[j] = saved.val[i.val + j])
  · rintro ⟨u, j⟩ ⟨hj, hul, hlo⟩
    dsimp only at hj hul hlo ⊢
    unfold plan.room.walk_root_loop0_loop1.body
    by_cases hlt : j < k
    · have hlt' : j.val < k.val := by scalar_tac
      simp only [hlt, ↓reduceIte]
      have hs : i.val + j.val ≤ Usize.max := by
        have := saved.property; scalar_tac
      step as ⟨i1, hi1⟩
      have hi1' : i1.val < saved.val.length := by omega
      rw [vec_idx i1 (List.getElem?_eq_getElem hi1')]
      simp only [bind_ok]
      have hju : j.val < u.val.length := by omega
      simp only [vec_idx_mut j (List.getElem?_eq_getElem hju), bind_ok]
      have hj1 : j.val + 1 ≤ Usize.max := by
        have := u.property; scalar_tac
      step as ⟨j1, hj1'⟩
      refine ⟨by omega, by simp [hul], fun jj h1 h2 hjj => ?_, by omega⟩
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set] at h1 ⊢
      split
      · rename_i heq
        subst heq
        simp only [hi1]
      · exact hlo jj (by simpa using h1) h2 (by omega)
    · have hge : k.val ≤ j.val := by scalar_tac
      simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨hul, ?_⟩
      apply List.ext_getElem
      · simp; omega
      · intro jj h1 h2
        simp only [List.getElem_take, List.getElem_drop]
        simp only [List.length_take] at h1
        exact hlo jj (by omega) (by omega) (by omega)
  · exact ⟨by simp, rfl, fun j _ _ hj => absurd hj (by simp)⟩

/-- `loop3` and `loop5`: the abstract places, `Occ.sa`. -/
theorem abs_sum_spec (abs : alloc.vec.Vec plan.room.Abs) (xs : List Abs) (h : AbsRep abs.val xs) :
    plan.room.walk_root_loop0_loop3 abs 0#u128 0#usize ⦃ r => r.val = cl (xs.map (·.a)).sum ⦄ := by
  have hlen : abs.val.length = xs.reverse.length := h.length_eq
  have hg := get_of_forall₂ h
  unfold plan.room.walk_root_loop0_loop3
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => abs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ abs.val.length ∧
      q.1.val = cl ((xs.reverse.take q.2.val).map (·.a)).sum)
  · rintro ⟨sa, j⟩ ⟨hj, hsa⟩
    dsimp only at hj hsa ⊢
    unfold plan.room.walk_root_loop0_loop3.body
    by_cases hlt : j < alloc.vec.Vec.len abs
    · have hlt' : j.val < abs.val.length := (vec_len_lt abs j).mp hlt
      simp only [hlt, ↓reduceIte]
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx j (List.getElem?_eq_getElem hlt')]
      simp only [bind_ok]
      have hx := hg j.val hlt' (by omega)
      step with sat_add_cl sa (abs.val[j.val]).a _ _ hsa hx.1 as ⟨s1, hs1⟩
      have hj1 : j.val + 1 ≤ Usize.max := by
        have := abs.property; scalar_tac
      step as ⟨j1, hj1'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs1, hj1', List.take_add_one, List.getElem?_eq_getElem (by omega : j.val < xs.reverse.length)]
      simp
    · have hge : ¬ j.val < abs.val.length := fun h => hlt ((vec_len_lt abs j).mpr h)
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hsa, List.take_of_length_le (by omega), List.map_reverse, List.sum_reverse]
  · exact ⟨by simp, by simp [cl_zero]⟩

theorem abs_sum5_spec (abs : alloc.vec.Vec plan.room.Abs) (xs : List Abs) (h : AbsRep abs.val xs) :
    plan.room.walk_root_loop0_loop5 abs 0#u128 0#usize ⦃ r => r.val = cl (xs.map (·.a)).sum ⦄ :=
  abs_sum_spec abs xs h

end Lemma.Link.RoomQ
