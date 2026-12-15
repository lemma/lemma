module
public import Proofs.Steps.GivenReadsBase

/-! Package F2-C3: a reading of a supplied value reads at most as many places as the value is
worth (`ReqVal.cost`), so that the vector of the places it reads has room for them. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir

theorem gvr_forces_len {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) : rt.length ≤ 1 := by
  cases h <;> simp

theorem gvr_instanceAt_len {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : rs.length ≤ q.length := by
  induction h with
  | root hq => simp
  | app hi he h hp hq ih => subst hq; simp; omega
  | row hi hD hmm hm ht h hp hq ih =>
    subst hq
    have := gvr_forces_len h
    simp; omega

theorem gvr_pathRead_len {c : Ctx} {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) : rs.length ≤ q.length := by
  cases h with
  | inst h hm => exact gvr_instanceAt_len h
  | missing hi hm hD hmm hg hb hr hq h =>
    subst hq
    have := gvr_instanceAt_len hi
    simp; omega

theorem gvr_pathsReadW_len {c : Ctx} {M : Memo} {w : Outcome} {qs : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsReadW c M w qs os rs) :
    rs.length ≤ (qs.map List.length).sum := by
  induction h with
  | nil => simp
  | read hok h hr ih =>
    have := gvr_pathRead_len h
    simp; omega
  | wrong hw hr ih => simp; omega

theorem gvr_sizePlaces_len (names : List (Nat × Nat)) (os : List Outcome) :
    (sizePlaces names os).length ≤ names.length := by
  unfold sizePlaces
  refine (List.length_filterMap_le _ _).trans ?_
  simp

theorem gvr_factors_cost (fs : List (Key × Nat × Nat × Int)) :
    (fs.map (·.1.length)).sum + fs.length ≤ (fs.map fun f => 8 * (f.1.length + 3)).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp; omega

/-- The places that the reading of a supplied value reads are at most as many as the value costs. -/
theorem gvr_reads_len {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ I l Tm T rv rs o) :
    rs.length ≤ rv.cost := by
  refine ReadsSup.rec (c := c) (M := M)
    (motive_1 := fun T rv rs o _ => rs.length ≤ rv.cost)
    (motive_2 := fun e xs rs os _ => rs.length ≤ ReqVal.costs xs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ h
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp
  · intros
    rename_i M' n fs os osS rj o' hs hj hg ho
    have h1 := gvr_pathsReadW_len hj
    have h2 := gvr_sizePlaces_len (fs.map fun f => (f.2.1, f.2.2.1)) os
    have h3 := gvr_factors_cost fs
    simp only [List.length_append, ReqVal.cost, List.length_map] at h1 h2 ⊢
    have : (fs.map (fun f => f.1.length)).sum = ((fs.map (·.1)).map List.length).sum := by
      simp [List.map_map, Function.comp_def]
    omega
  · intros; simp
  · intros
    rename_i r a b ra rb oa ob o' hs ha hb ho iha ihb
    simp only [List.length_append, ReqVal.cost]; omega
  · intros
    rename_i e items rs os o' hs h ho ih
    simp only [ReqVal.cost]; omega
  · intros; simp
  · intros; simp
  · intros; simp [ReqVal.costs]
  · intros
    rename_i e x rest rs rr o' os' h hr ih1 ih2
    simp only [List.length_append, ReqVal.costs]; omega

theorem gvr_items_reads_len {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ I l Tm e xs rs os) : rs.length ≤ ReqVal.costs xs := by
  induction xs generalizing rs os with
  | nil => cases h; simp
  | cons y ys ih =>
    cases h with
    | cons h1 h2 =>
      have := gvr_reads_len h1
      have := ih h2
      simp only [List.length_append, ReqVal.costs]
      omega

end Lemma.Link
