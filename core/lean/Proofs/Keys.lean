import Proofs.Basic
import Specification.Core

/-! Sets of keys that are waited for (`core/src/evaluation/key_sets.rs`): ascending lists of needs. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer Specification

/-- The order of what is wrong with a key. -/
def lackOrder : Lack → Nat
  | .Missing => 0
  | .Shape => 1
  | .Refused m => m.val + 2

theorem lackOrder_inj {a b : Lack} (h : lackOrder a = lackOrder b) : a = b := by
  cases a <;> cases b <;> simp only [lackOrder] at h <;> try first | rfl | omega
  rename_i m m'
  rw [show m = m' by scalar_tac]

/-- The order of needs: by key, then by what is wrong there. -/
def Before (a b : Need) : Prop :=
  a.place.frame.val < b.place.frame.val ∨ a.place.frame.val = b.place.frame.val ∧
    (a.place.term.val < b.place.term.val ∨
      a.place.term.val = b.place.term.val ∧ lackOrder a.lack < lackOrder b.lack)

theorem Before.trans {a b c : Need} (h : Before a b) (h' : Before b c) : Before a c := by
  unfold Before at *; omega

theorem Before.irrefl (a : Need) : ¬ Before a a := by unfold Before; omega

theorem Before.total {a b : Need} (h : ¬ Before a b) (h' : ¬ Before b a) : a = b := by
  obtain ⟨⟨af, ap⟩, al⟩ := a
  obtain ⟨⟨bf, bp⟩, bl⟩ := b
  simp only [Before] at *
  have h1 : af = bf := by scalar_tac
  have h2 : ap = bp := by scalar_tac
  have h3 : al = bl := lackOrder_inj (by omega)
  rw [h1, h2, h3]

/-- An ascending list of needs. -/
def Ascending (l : List Need) : Prop := l.Pairwise Before

theorem Ascending.nodup {l : List Need} (h : Ascending l) : l.Nodup :=
  List.Pairwise.imp (by intro a b hab he; subst he; exact Before.irrefl _ hab) h

@[step]
theorem place_before_spec (a b : Place) : evaluation.key_sets.place_before a b ⦃ r => r = true ↔
    a.frame.val < b.frame.val ∨ a.frame.val = b.frame.val ∧ a.term.val < b.term.val ⦄ := by
  unfold evaluation.key_sets.place_before
  split_ifs with h h'
  · simp only [spec_ok, true_iff]
    left; scalar_tac
  · simp only [spec_ok, decide_eq_true_eq]
    constructor
    · intro h2; right; scalar_tac
    · intro h2; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    have : a.frame.val ≠ b.frame.val := by scalar_tac
    scalar_tac

@[step]
theorem lack_before_spec (a b : Lack) :
    evaluation.key_sets.lack_before a b ⦃ r => r = true ↔ lackOrder a < lackOrder b ⦄ := by
  unfold evaluation.key_sets.lack_before
  cases a <;> cases b <;>
    simp [evaluation.key_sets.is_missing, evaluation.key_sets.is_refused,
      evaluation.key_sets.refused_before, lackOrder]

@[step]
theorem before_spec (a b : Need) :
    evaluation.key_sets.before a b ⦃ r => r = true ↔ Before a b ⦄ := by
  unfold evaluation.key_sets.before
  step as ⟨b1, hb1⟩
  split_ifs with h
  · simp only [spec_ok, true_iff]
    have := hb1.mp h
    unfold Before; omega
  · step as ⟨b2, hb2⟩
    have hn : ¬ _ := fun x => h (hb1.mpr x)
    split_ifs with h2
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      have := hb2.mp h2
      unfold Before; omega
    · have hn2 : ¬ _ := fun x => h2 (hb2.mpr x)
      step as ⟨r, hr⟩
      rw [hr]
      unfold Before; omega

/-- The finite set of needs that all needs are drawn from. -/
abbrev Universe := Finset Need

theorem length_le_card {l : List Need} (U : Universe) (hl : Ascending l) (h : ∀ k ∈ l, k ∈ U) :
    l.length ≤ U.card := by
  classical
  rw [← List.toFinset_card_of_nodup hl.nodup]
  exact Finset.card_le_card (fun k hk => h k (List.mem_toFinset.mp hk))

/-- Cloning a need gives the same need. -/
theorem need_clone (n : Need) : Need.Insts.CoreCloneClone.clone n = ok n := rfl

@[step]
theorem one_spec (k : Need) : evaluation.key_sets.one k ⦃ r => r.val = [k] ⦄ := by
  unfold evaluation.key_sets.one math.vectors.pushed
  step*

/-- How `next` chooses. -/
@[step]
theorem next_spec (a b : Slice Need) (i j : Usize) (hi : i.val ≤ a.length) (hj : j.val ≤ b.length)
    (h : i.val < a.length ∨ j.val < b.length) :
    evaluation.key_sets.next a b i j ⦃ r =>
      match r with
      | .Left => ∃ hi : i.val < a.val.length, ∀ hj : j.val < b.val.length,
          Before a.val[i.val] b.val[j.val]
      | .Right => ∃ hj : j.val < b.val.length, ∀ hi : i.val < a.val.length,
          Before b.val[j.val] a.val[i.val]
      | .Both => ∃ hi : i.val < a.val.length, ∃ hj : j.val < b.val.length,
          a.val[i.val] = b.val[j.val] ⦄ := by
  unfold evaluation.key_sets.next
  step*
  refine ⟨by scalar_tac, by scalar_tac, ?_⟩
  simp_all
  exact Before.total ‹_› ‹_›

@[step]
theorem more_spec (a b : Slice Need) (i j : Usize) :
    evaluation.key_sets.more a b i j ⦃ r => r = true ↔ i.val < a.length ∨ j.val < b.length ⦄ := by
  unfold evaluation.key_sets.more
  step*

/-- Where the union of two lists stands. -/
structure Merging (a b : List Need) (all : List Need) (i j : Nat) : Prop where
  iLe : i ≤ a.length
  jLe : j ≤ b.length
  ascending : Ascending all
  mem : ∀ k, k ∈ all ↔ k ∈ a.take i ∨ k ∈ b.take j
  left : ∀ x ∈ all, ∀ y ∈ a.drop i, Before x y
  right : ∀ x ∈ all, ∀ y ∈ b.drop j, Before x y

theorem Merging.swap {a b all : List Need} {i j : Nat} (h : Merging a b all i j) :
    Merging b a all j i :=
  ⟨h.jLe, h.iLe, h.ascending, fun k => (h.mem k).trans Or.comm, h.right, h.left⟩

theorem Ascending.push {l : List Need} (h : Ascending l) {k : Need} (hk : ∀ x ∈ l, Before x k) :
    Ascending (l ++ [k]) := by
  simp only [Ascending, List.pairwise_append]
  exact ⟨h, by simp, by simpa using hk⟩

theorem Ascending.drop {l : List Need} (h : Ascending l) {i : Nat} (hi : i < l.length) :
    ∀ y ∈ l.drop (i + 1), Before l[i] y := by
  have h' : Ascending (l.drop i) := List.Pairwise.sublist (List.drop_sublist i l) h
  rw [List.drop_eq_getElem_cons hi] at h'
  exact (List.pairwise_cons.mp h').1

/-- Everything from a position on is after what is before the element there. -/
theorem Ascending.after {l : List Need} (h : Ascending l) {j : Nat} {k : Need}
    (hk : ∀ hj : j < l.length, Before k l[j]) : ∀ y ∈ l.drop j, Before k y := by
  by_cases hj : j < l.length
  · rw [List.drop_eq_getElem_cons hj]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hk hj
    · exact (hk hj).trans (h.drop hj y hy)
  · simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt hj)]

theorem Merging.takeLeft {a b all : List Need} {i j : Nat} (h : Merging a b all i j)
    (ha : Ascending a) (hb : Ascending b) (hi : i < a.length)
    (hk : ∀ hj : j < b.length, Before a[i] b[j]) :
    Merging a b (all ++ [a[i]]) (i + 1) j where
  iLe := hi
  jLe := h.jLe
  ascending := h.ascending.push fun x hx =>
    h.left x hx _ (by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self)
  mem k := by
    rw [List.take_succ_eq_append_getElem hi]
    simp only [List.mem_append, List.mem_singleton, h.mem]
    tauto
  left x hx y hy := by
    rcases List.mem_append.mp hx with hx | hx
    · refine h.left x hx y ?_
      rw [List.drop_eq_getElem_cons hi]
      exact List.mem_cons_of_mem _ hy
    · rw [List.mem_singleton.mp hx]
      exact ha.drop hi y hy
  right x hx y hy := by
    rcases List.mem_append.mp hx with hx | hx
    · exact h.right x hx y hy
    · rw [List.mem_singleton.mp hx]
      exact hb.after hk y hy

theorem Merging.takeBoth {a b all : List Need} {i j : Nat} (h : Merging a b all i j)
    (ha : Ascending a) (hb : Ascending b) (hi : i < a.length) (hj : j < b.length)
    (he : a[i] = b[j]) : Merging a b (all ++ [a[i]]) (i + 1) (j + 1) where
  iLe := hi
  jLe := hj
  ascending := h.ascending.push fun x hx =>
    h.left x hx _ (by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self)
  mem k := by
    rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hj]
    simp only [List.mem_append, List.mem_singleton, h.mem, he]
    tauto
  left x hx y hy := by
    rcases List.mem_append.mp hx with hx | hx
    · refine h.left x hx y ?_
      rw [List.drop_eq_getElem_cons hi]
      exact List.mem_cons_of_mem _ hy
    · rw [List.mem_singleton.mp hx]
      exact ha.drop hi y hy
  right x hx y hy := by
    rcases List.mem_append.mp hx with hx | hx
    · refine h.right x hx y ?_
      rw [List.drop_eq_getElem_cons hj]
      exact List.mem_cons_of_mem _ hy
    · rw [List.mem_singleton.mp hx, he]
      exact hb.drop hj y hy

/-- The needs of an outcome are from a set, not larger than a list can be. -/
structure Bounded (U : Universe) (l : List Need) : Prop where
  ascending : Ascending l
  mem : ∀ k ∈ l, k ∈ U

@[step]
theorem union_loop_spec (U : Universe) (hU : U.card ≤ Usize.max) (a b : Slice Need)
    (ha : Bounded U a.val) (hb : Bounded U b.val) (all : alloc.vec.Vec Need) (i j : Usize)
    (h : Merging a.val b.val all.val i.val j.val) :
    evaluation.key_sets.union_loop a b all i j ⦃ r => Bounded U r.val ∧
      ∀ k, k ∈ r.val ↔ k ∈ a.val ∨ k ∈ b.val ⦄ := by
  unfold evaluation.key_sets.union_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec Need × Usize × Usize) =>
      (a.length - p.2.1.val) + (b.length - p.2.2.val))
    (inv := fun p => Merging a.val b.val p.1.val p.2.1.val p.2.2.val)
  · rintro ⟨all, i, j⟩ h
    have hin : ∀ k ∈ all.val, k ∈ U := fun k hk => by
      rcases (h.mem k).mp hk with hk | hk
      · exact ha.mem k (List.mem_of_mem_take hk)
      · exact hb.mem k (List.mem_of_mem_take hk)
    have h1 := h.iLe
    have h2 := h.jLe
    simp only at h h1 h2 ⊢
    have room : ∀ k : Need, Ascending (all.val ++ [k]) → k ∈ U → all.length < Usize.max := by
      intro k hk hkU
      have := length_le_card U hk (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hin x hx
        · rw [List.mem_singleton.mp hx]; exact hkU)
      simp at this
      scalar_tac
    unfold evaluation.key_sets.union_loop.body
    step as ⟨m, hm'⟩
    split_ifs with hm
    · rw [hm'] at hm
      step as ⟨f, hf⟩
      cases f with
      | Left =>
        obtain ⟨hi, hk⟩ := hf
        have m := h.takeLeft ha.ascending hb.ascending hi hk
        have := room _ m.ascending (ha.mem _ (List.getElem_mem hi))
        step*
      | Right =>
        obtain ⟨hj, hk⟩ := hf
        have m := (h.swap.takeLeft hb.ascending ha.ascending hj hk).swap
        have := room _ m.ascending (hb.mem _ (List.getElem_mem hj))
        step*
      | Both =>
        obtain ⟨hi, hj, hk⟩ := hf
        have m := h.takeBoth ha.ascending hb.ascending hi hj hk
        have := room _ m.ascending (ha.mem _ (List.getElem_mem hi))
        step*
    · have hi : i.val = a.val.length := by scalar_tac
      have hj : j.val = b.val.length := by scalar_tac
      simp only [spec_ok]
      refine ⟨⟨h.ascending, hin⟩, fun k => ?_⟩
      rw [h.mem, hi, hj, List.take_length, List.take_length]
  · exact h

@[step]
theorem union_spec (U : Universe) (hU : U.card ≤ Usize.max) (a b : Slice Need)
    (ha : Bounded U a.val) (hb : Bounded U b.val) :
    evaluation.key_sets.union a b ⦃ r => Bounded U r.val ∧
      ∀ k, k ∈ r.val ↔ k ∈ a.val ∨ k ∈ b.val ⦄ := by
  unfold evaluation.key_sets.union
  exact union_loop_spec U hU a b ha hb _ _ _
    ⟨by simp, by simp, by simp [Ascending], by simp, by simp, by simp⟩

/-! ## Unions of many sets -/

/-- Runs: ascending lists of needs from a set. -/
def RunsOk (U : Universe) (runs : List (alloc.vec.Vec Need)) : Prop := ∀ r ∈ runs, Bounded U r.val

/-- What runs have. -/
def InRuns (runs : List (alloc.vec.Vec Need)) (n : Need) : Prop := ∃ r ∈ runs, n ∈ r.val

theorem InRuns.append {runs more : List (alloc.vec.Vec Need)} {n : Need} :
    InRuns (runs ++ more) n ↔ InRuns runs n ∨ InRuns more n := by
  simp [InRuns, or_and_right, exists_or]

/-- Two lists after each other, when all of the second is after all of the first. -/
theorem Bounded.append {U : Universe} {a b : List Need} (ha : Bounded U a) (hb : Bounded U b)
    (h : ∀ x ∈ a, ∀ y ∈ b, Before x y) : Bounded U (a ++ b) :=
  ⟨List.pairwise_append.mpr ⟨ha.ascending, hb.ascending, h⟩, fun k hk =>
    (List.mem_append.mp hk).elim (ha.mem k) (hb.mem k)⟩

@[step]
theorem continues_spec (U : Universe) (run ns : Slice Need) (hr : Bounded U run.val)
    (hn : Bounded U ns.val) :
    evaluation.key_sets.continues run ns ⦃ b => b = true → Bounded U (run.val ++ ns.val) ⦄ := by
  unfold evaluation.key_sets.continues core.slice.Slice.is_empty
  simp only [bind_ok, decide_eq_true_eq]
  split_ifs with h1 h2
  · have : run.val = [] := List.length_eq_zero_iff.mp h1
    simpa [this] using hn
  · have : ns.val = [] := List.length_eq_zero_iff.mp h2
    simpa [this] using hr
  · have h1' : 0 < run.val.length := by scalar_tac
    have h2' : 0 < ns.val.length := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨last, hlast⟩
    step as ⟨first, hfirst⟩
    step as ⟨b, hb⟩
    rename_i hbt
    have hlf := hb.mp hbt
    refine hr.append hn fun x hx y hy => ?_
    have hy' : Before last y := by
      refine Ascending.after hn.ascending (j := 0) (fun _ => ?_) y (by simpa using hy)
      exact hfirst ▸ hlf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    by_cases hje : j = i.val
    · subst hje
      exact hlast ▸ hy'
    · refine Before.trans ?_ hy'
      rw [hlast]
      exact List.pairwise_iff_getElem.mp hr.ascending j i.val hj (by scalar_tac) (by scalar_tac)

/-- The last run can be extended with the needs. -/
@[step]
theorem continues_last_spec (U : Universe) (runs : Slice (alloc.vec.Vec Need)) (ns : Slice Need)
    (h : RunsOk U runs.val) (hn : Bounded U ns.val) :
    evaluation.key_sets.continues_last runs ns ⦃ b => b = true →
      ∃ front run, runs.val = front ++ [run] ∧ Bounded U (run.val ++ ns.val) ⦄ := by
  unfold evaluation.key_sets.continues_last core.slice.Slice.is_empty
  simp only [bind_ok, decide_eq_true_eq]
  split_ifs with h1
  · simp
  · have h1' : runs.val ≠ [] := fun he => h1 (by simp [he])
    have h2' : 0 < runs.val.length := List.length_pos_iff.mpr h1'
    step as ⟨i, hi⟩
    step as ⟨v, hv⟩
    have hl : v = runs.val.getLast h1' := by
      rw [hv, List.getLast_eq_getElem]
      simp [hi]
    have hm : v ∈ runs.val := hl ▸ List.getLast_mem h1'
    have hc := continues_spec U (alloc.vec.Vec.deref v) ns (by simpa using h v hm) hn
    step with hc as ⟨b, hb⟩
    rename_i hbt
    refine ⟨runs.val.dropLast, v, ?_, by simpa using hb hbt⟩
    rw [hl, List.dropLast_append_getLast]

/-- The last run, extended with the needs. -/
@[step]
theorem extend_last_spec (U : Universe) (hU : U.card ≤ Usize.max)
    (runs : alloc.vec.Vec (alloc.vec.Vec Need)) (ns : Slice Need)
    {front : List (alloc.vec.Vec Need)} {run : alloc.vec.Vec Need}
    (hruns : runs.val = front ++ [run]) (h : Bounded U (run.val ++ ns.val)) :
    evaluation.key_sets.extend_last runs ns ⦃ r => ∃ run' : alloc.vec.Vec Need,
      r.val = front ++ [run'] ∧ run'.val = run.val ++ ns.val ⦄ := by
  unfold evaluation.key_sets.extend_last
  have hlen : runs.val.length = front.length + 1 := by simp [hruns]
  step as ⟨last, hlast⟩
  have hlf : last.val = front.length := by scalar_tac
  unfold evaluation.key_sets.extend_last_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec (alloc.vec.Vec Need) × Usize) => ns.val.length - p.2.val)
    (inv := fun p => p.2.val ≤ ns.val.length ∧ ∃ run' : alloc.vec.Vec Need,
      p.1.val = front ++ [run'] ∧ run'.val = run.val ++ ns.val.take p.2.val)
  · rintro ⟨runs', i⟩ ⟨hi, run', hr, hr'⟩
    simp only at hi hr hr' ⊢
    unfold evaluation.key_sets.extend_last_loop.body
    simp only
    split_ifs with hc
    · have hi' : i.val < ns.val.length := by scalar_tac
      have hlt : last.val < runs'.length := by
        simp [alloc.vec.Vec.length, hr, hlf]
      step as ⟨v, back, hv, hb⟩
      have hve : v = run' := by
        rw [hv]
        simp [hr, hlf]
      subst hve
      step as ⟨n, hne⟩
      have hroom : v.length < Usize.max := by
        have := length_le_card U h.ascending h.mem
        simp only [List.length_append] at this
        have hvl : v.val.length = run.val.length + i.val := by
          rw [hr', List.length_append, List.length_take]; omega
        simp only [alloc.vec.Vec.length]
        omega
      step as ⟨v1, hv1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, ⟨v1, ?_, ?_⟩, by omega⟩
      · simp [hb, hr, hlf]
      · rw [hv1, hr', hi2, List.take_succ_eq_append_getElem hi', hne, List.append_assoc]
    · have : i.val = ns.val.length := by scalar_tac
      simp only [spec_ok]
      exact ⟨run', hr, by rw [hr', this, List.take_length]⟩
  · exact ⟨by simp, run, hruns, by simp⟩

@[step]
theorem with_set_spec (U : Universe) (hU : U.card ≤ Usize.max)
    (runs : alloc.vec.Vec (alloc.vec.Vec Need)) (ns : Slice Need) (h : RunsOk U runs.val)
    (hn : Bounded U ns.val) (hl : runs.length < Usize.max) :
    evaluation.key_sets.with_set runs ns ⦃ r => RunsOk U r.val ∧ r.val ≠ [] ∧
      r.length ≤ runs.length + 1 ∧ ∀ n, InRuns r.val n ↔ InRuns runs.val n ∨ n ∈ ns.val ⦄ := by
  unfold evaluation.key_sets.with_set
  have hcl := continues_last_spec U (alloc.vec.Vec.deref runs) ns (by simpa using h) hn
  step with hcl as ⟨b, hb⟩
  split_ifs with hc
  · obtain ⟨front, run, hr, hrun⟩ := hb hc
    rw [deref_val] at hr
    have he := extend_last_spec U hU runs ns hr hrun
    step with he as ⟨r, run', hr', hrun'⟩
    refine ⟨?_, by simp [hr'], by simp [alloc.vec.Vec.length, hr, hr'], fun n => ?_⟩
    · intro x hx
      rw [hr'] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h x (by rw [hr]; exact List.mem_append_left _ hx)
      · rw [List.mem_singleton.mp hx, hrun']
        exact hrun
    · rw [hr', hr, InRuns.append, InRuns.append]
      simp [InRuns, hrun', or_assoc]
  · unfold math.vectors.pushed
    step as ⟨runs', hr⟩
    have he := extend_last_spec U hU runs' ns hr (by simpa using hn)
    step with he as ⟨r, run', hr', hrun'⟩
    refine ⟨?_, by simp [hr'], by simp [alloc.vec.Vec.length, hr'], fun n => ?_⟩
    · intro x hx
      rw [hr'] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · rw [List.mem_singleton.mp hx, hrun']
        simpa using hn
    · rw [hr', InRuns.append]
      simp [InRuns, hrun']

@[step]
theorem union_nothing_spec (U : Universe) (hU : U.card ≤ Usize.max) (a : Slice Need)
    (ha : Bounded U a.val) :
    evaluation.key_sets.union a (Array.to_slice (Std.Array.empty Need)) ⦃ r => Bounded U r.val ∧
      ∀ k, k ∈ r.val ↔ k ∈ a.val ⦄ := by
  have he : (Array.to_slice (Std.Array.empty Need)).val = [] :=
    List.length_eq_zero_iff.mp (Std.Array.empty Need).property
  refine spec_mono (union_spec U hU a _ ha ⟨by simp [he, Ascending], by simp [he]⟩) fun r hr => ?_
  simpa [he] using hr

/-- A run and the next. -/
theorem merge_run_needs_spec (U : Universe) (hU : U.card ≤ Usize.max)
    (runs : Slice (alloc.vec.Vec Need)) (i : Usize) (hi : i.val < runs.val.length)
    (h : RunsOk U runs.val) :
    evaluation.key_sets.merge_run runs i ⦃ r => Bounded U r.val ∧
      ∀ n, n ∈ r.val ↔ InRuns ((runs.val.drop i.val).take 2) n ⦄ := by
  unfold evaluation.key_sets.merge_run
  simp only
  step as ⟨left, hleft⟩
  rw [List.drop_eq_getElem_cons hi]
  split_ifs with hone
  · have hlast : i.val + 1 = runs.val.length := by scalar_tac
    step as ⟨v, hv⟩
    simp only [lift, bind_ok]
    have hm : v ∈ runs.val := hv ▸ List.getElem_mem hi
    refine spec_mono (union_nothing_spec U hU (alloc.vec.Vec.deref v) (by simpa using h v hm))
      fun r ⟨hr, hrm⟩ => ⟨hr, fun n => ?_⟩
    rw [hrm, List.drop_eq_nil_of_le (by omega), deref_val, hv]
    simp [InRuns]
  · have hmore : i.val + 1 < runs.val.length := by scalar_tac
    step as ⟨v, hv⟩
    step as ⟨i3, hi3⟩
    step as ⟨v1, hv1⟩
    have hm : v ∈ runs.val := hv ▸ List.getElem_mem hi
    have hm1 : v1 ∈ runs.val := hv1 ▸ List.getElem_mem (by omega)
    refine spec_mono (union_spec U hU (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref v1)
      (by simpa using h v hm) (by simpa using h v1 hm1)) fun r ⟨hr, hrm⟩ => ⟨hr, fun n => ?_⟩
    rw [hrm, List.drop_eq_getElem_cons hmore, deref_val, deref_val, hv, hv1]
    simp only [InRuns, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, hi3]

@[step]
theorem after_two_spec (count i : Usize) (h : i.val ≤ count.val) :
    evaluation.sorting.after_two count i ⦃ r => r.val = min count.val (i.val + 2) ⦄ := by
  unfold evaluation.sorting.after_two
  step*

/-- The runs, every two of them merged, have the same needs. -/
theorem merge_runs_needs_spec (U : Universe) (hU : U.card ≤ Usize.max)
    (runs : Slice (alloc.vec.Vec Need)) (h : RunsOk U runs.val) :
    evaluation.key_sets.merge_runs runs ⦃ r => RunsOk U r.val ∧
      (∀ n, InRuns r.val n ↔ InRuns runs.val n) ∧
      2 * r.val.length ≤ runs.val.length + 1 ⦄ := by
  unfold evaluation.key_sets.merge_runs evaluation.key_sets.merge_runs_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Need) × Usize) =>
      runs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ runs.val.length ∧ RunsOk U q.1.val ∧
      (∀ n, InRuns q.1.val n ↔ InRuns (runs.val.take q.2.val) n) ∧
      (2 * q.1.val.length = q.2.val ∨
        q.2.val = runs.val.length ∧ 2 * q.1.val.length = runs.val.length + 1))
  · rintro ⟨merged, i⟩ ⟨hi, hok, hm, hl⟩
    simp only at hi hok hm hl ⊢
    unfold evaluation.key_sets.merge_runs_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < runs.val.length := by scalar_tac
      step with merge_run_needs_spec U hU runs i hlt h as ⟨v, hv, hvm⟩
      unfold math.vectors.pushed
      have hroom : merged.length < Usize.max := by simp only [alloc.vec.Vec.length]; scalar_tac
      step as ⟨merged', hmerged⟩
      step as ⟨i', hi'⟩
      have hlm : merged'.val.length = merged.val.length + 1 := by simp [hmerged]
      have hrl : (Slice.len runs).val = runs.val.length := by simp
      refine ⟨by omega, ?_, fun n => ?_, by omega, by omega⟩
      · rw [hmerged]
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hok x hx
        · exact List.mem_singleton.mp hx ▸ hv
      · have ht : runs.val.take i'.val = runs.val.take i.val ++ (runs.val.drop i.val).take 2 := by
          rw [← List.take_add, List.take_eq_take_iff]
          omega
        rw [hmerged, ht, InRuns.append, InRuns.append, hm, ← hvm]
        simp [InRuns]
    · simp only [spec_ok]
      have : i.val = runs.val.length := by scalar_tac
      rw [this, List.take_length] at hm
      exact ⟨hok, hm, by omega⟩
  · exact ⟨by simp, by simp [RunsOk], by simp [InRuns], by simp⟩

@[step]
theorem set_of_spec (U : Universe) (hU : U.card ≤ Usize.max)
    (runs : alloc.vec.Vec (alloc.vec.Vec Need)) (h : RunsOk U runs.val) :
    evaluation.key_sets.set_of runs ⦃ r => Bounded U r.val ∧
      ∀ n, n ∈ r.val ↔ InRuns runs.val n ⦄ := by
  unfold evaluation.key_sets.set_of
  have hloop : evaluation.key_sets.set_of_loop runs ⦃ r => RunsOk U r.val ∧
      (∀ n, InRuns r.val n ↔ InRuns runs.val n) ∧ r.val.length ≤ 1 ⦄ := by
    unfold evaluation.key_sets.set_of_loop
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Need)) => q.val.length)
      (inv := fun q => RunsOk U q.val ∧ ∀ n, InRuns q.val n ↔ InRuns runs.val n)
    · rintro q ⟨hq, hm⟩
      unfold evaluation.key_sets.set_of_loop.body
      simp only
      split_ifs with hc
      · have hms := merge_runs_needs_spec U hU (alloc.vec.Vec.deref q) (by simpa using hq)
        step with hms as ⟨q', hq', hm', hlen⟩
        rw [deref_val] at hm' hlen
        exact ⟨hq', fun n => (hm' n).trans (hm n), by scalar_tac⟩
      · simp only [spec_ok]
        exact ⟨hq, hm, by scalar_tac⟩
    · exact ⟨h, fun n => Iff.rfl⟩
  step with hloop as ⟨r, hr, hm, hlen⟩
  split_ifs with hone
  · obtain ⟨x, hx⟩ : ∃ x, r.val = [x] := List.length_eq_one_iff.mp (by scalar_tac)
    step as ⟨v, hv⟩
    simp only [lift, bind_ok]
    have hvx : v = x := by rw [hv]; simp [hx]
    refine spec_mono (union_nothing_spec U hU (alloc.vec.Vec.deref v)
      (by simpa using hr v (by simp [hx, hvx]))) fun s ⟨hs, hsm⟩ => ⟨hs, fun n => ?_⟩
    rw [hsm, ← hm]
    simp [InRuns, hx, hvx]
  · simp only [spec_ok]
    have hnil : r.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    refine ⟨⟨by simp [Ascending], by simp⟩, fun n => ?_⟩
    rw [← hm, hnil]
    simp [InRuns]

end Lemma.Proofs
