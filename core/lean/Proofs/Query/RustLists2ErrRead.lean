module

public import Proofs.Query.AStepErrRead
public import Proofs.Query.RustLists2LookSets
public import Proofs.Query.RustSearchLeavesF
public import Proofs.Query.RustSearchTotal

/-! Part C8 of goal 5, run 4: **the error reads of `lookup`** (`AStepErrRead`, part EP), and its
search over a key place whose set is empty.

`lookup` reports the table place when its set is not given (read first), or the first distinct key
place whose set is not given, the table and all distinct key places before it given with sets that
are not empty (`reps_in_order`). A run of `Step.lookup` reads the table, then every key in order;
the keys read before the first occurrence of a distinct key are earlier distinct keys
(`lookupKeys_before`).

- `lookup_errRead`: a place read at `k`, not before, after places given with outcomes, is an error
  read.
- `lookup_keyErr_read`: the error of `reps_in_order` at the distinct key `d` is an error read.
- `lookup_wit_none`, `lookup_search_empty_sets`: with a place read with no outcome, the search in
  the mode `Pass` gathers nothing and reads nothing.
- `lookup_no_miss`: with the table given and the distinct keys given up to one whose set is empty,
  the search in the mode `Pass` misses no place: every node needs the table or the keys in order,
  and no node has a witness of the empty one. -/

@[expose] public section

open Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.QuerySearch
open Lemma.Link.QueryAStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {w : World}

theorem gets_getElem? {M : Memo} : ∀ {ps : List Place} {os : List Outcome}, Gets M ps os →
    ∀ {k : Nat} {p : Place}, ps[k]? = some p → os[k]? = M p
  | _, _, .nil, k, p, h => by simp at h
  | _, _, .cons hM _, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [hM]
  | _, _, .cons _ hr, k + 1, p, h => by
    simpa using gets_getElem? hr (by simpa using h)

open Classical in
/-- **A `lookup` reads `σ` after places given** with outcomes, when `σ` is in the reads of the step
at `k`, not before, and every place before it is given and has an outcome. -/
theorem lookup_errRead {gv : List Place} {Φ : Ir.Frame} {tb : Expr} {ks : List Expr} {σ : Place}
    {k : Nat} (hk : (lookupPs Φ tb ks)[k]? = some σ) (hnot : σ ∉ (lookupPs Φ tb ks).take k)
    (hpre : ∀ r ∈ (lookupPs Φ tb ks).take k, r ∈ gv ∧ ∃ x, MayOut w r x) :
    AStepErrRead w gv ⟨Φ, .lookup tb ks⟩ σ := by
  set ps := lookupPs Φ tb ks with hps
  let M : Memo := fun p => if h : p ∈ ps.take k then some (hpre p h).2.choose else some presentOut
  obtain ⟨os, hos⟩ := gets_exists (M := M) (ps := ps) (fun p _ => by
    by_cases h : p ∈ ps.take k
    · exact ⟨_, dite_eq_left h⟩
    · exact ⟨_, dite_eq_right h⟩)
  have hσ : os[k]? = some presentOut := by
    rw [gets_getElem? hos hk]
    exact dite_eq_right hnot
  have hall : ¬ os.all Outcome.IsVal = true := by
    intro hall
    have := List.all_eq_true.mp hall _ (List.mem_of_getElem? hσ)
    simp [presentOut, Outcome.IsVal] at this
  obtain ⟨o, ho, -, -⟩ := combined_some hall
  refine ⟨M, ps, o, k, Step.lookup hos ?_, hk, fun j hj r hr => ?_⟩
  · unfold strict
    rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
    exact ho
  · have hm : r ∈ ps.take k := List.mem_iff_getElem?.mpr ⟨j, by
      rw [List.getElem?_take]; simp [hj, hr]⟩
    refine ⟨(hpre r hm).1, fun o' hM => ?_⟩
    have : M r = some (hpre r hm).2.choose := dite_eq_left hm
    rw [this] at hM
    cases hM
    exact (hpre r hm).2.choose_spec

/-- The distinct keys after more keys extend those before. -/
theorem lookupStep_fold_prefix (rest : List Expr) :
    ∀ acc : List Expr × List Nat, ∃ X, (rest.foldl lookupStep acc).1 = acc.1 ++ X := by
  induction rest with
  | nil => exact fun acc => ⟨[], by simp⟩
  | cons e rest ih =>
    intro acc
    obtain ⟨X, hX⟩ := ih (lookupStep acc e)
    simp only [List.foldl_cons, hX]
    unfold lookupStep
    split
    · exact ⟨X, rfl⟩
    · exact ⟨[e] ++ X, by simp⟩

/-- The distinct keys of a prefix of the keys are a prefix of the distinct keys. -/
theorem lookupKeys_append (pre rest : List Expr) :
    ∃ X, (lookupKeys (pre ++ rest)).1 = (lookupKeys pre).1 ++ X := by
  unfold lookupKeys
  rw [List.foldl_append]
  exact lookupStep_fold_prefix rest _

/-- A key not among the keys before it is the next distinct key. -/
theorem lookupKeys_split (Φ : Ir.Frame) (pre rest : List Expr) {e : Expr} (he : e ∉ pre) :
    ∃ X, (lookupKeys (pre ++ e :: rest)).1 = (lookupKeys pre).1 ++ e :: X := by
  have hn : firstIdx e (lookupKeys pre).1 = none := by
    cases h : firstIdx e (lookupKeys pre).1 with
    | none => rfl
    | some d =>
      exact absurd ((lookupKeys_mem Φ pre e).mp (List.mem_of_getElem? (firstIdx_some h))) he
  unfold lookupKeys at hn ⊢
  rw [List.foldl_append, List.foldl_cons]
  generalize pre.foldl lookupStep ([], []) = acc at hn ⊢
  obtain ⟨X, hX⟩ := lookupStep_fold_prefix rest (lookupStep acc e)
  refine ⟨X, ?_⟩
  rw [hX]
  unfold lookupStep
  rw [hn]
  simp

/-- **The keys read before the first occurrence of the distinct key `d`** are earlier distinct
keys. -/
theorem lookupKeys_before (Φ : Ir.Frame) {ks : List Expr} {d : Nat} {e : Expr}
    (hd : (lookupKeys ks).1[d]? = some e) {pre rest : List Expr} (hks : ks = pre ++ rest)
    (he : e ∉ pre) : ∀ e' ∈ pre, e' ∈ (lookupKeys ks).1.take d := by
  intro e' he'
  obtain ⟨X, hX⟩ := lookupKeys_append pre rest
  rw [← hks] at hX
  have hin : e' ∈ (lookupKeys pre).1 := (lookupKeys_mem Φ pre e').mpr he'
  have hle : (lookupKeys pre).1.length ≤ d := by
    by_contra hlt
    push Not at hlt
    rw [hX, List.getElem?_append_left hlt] at hd
    exact he ((lookupKeys_mem Φ pre e).mp (List.mem_of_getElem? hd))
  rw [hX, List.take_append, List.take_of_length_le hle]
  exact List.mem_append_left _ hin

/-- The first occurrence of a member. -/
theorem split_first {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ l →
    ∃ pre rest, l = pre ++ a :: rest ∧ a ∉ pre
  | [], h => by cases h
  | b :: l, h => by
    by_cases hb : b = a
    · exact ⟨[], l, by rw [hb]; rfl, by simp⟩
    · have h' : a ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hb
        · exact h
      obtain ⟨pre, rest, rfl, hn⟩ := split_first h'
      refine ⟨b :: pre, rest, rfl, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hb h.symm, hn⟩

open Classical in
/-- **The error of `reps_in_order` in `lookup`**: the distinct key place `σ` at `d` is not given,
the table and the distinct key places before it are given and have outcomes; a step of `lookup`
reads it after them. -/
theorem lookup_keyErr_read {gv : List Place} {Φ : Ir.Frame} {tb : Expr} {ks : List Expr} {d : Nat}
    {e : Expr} (hd : (lookupKeys ks).1[d]? = some e) (hσ : (⟨Φ, e⟩ : Place) ∉ gv)
    (htb : (⟨Φ, tb⟩ : Place) ∈ gv) (htbo : ∃ x, MayOut w ⟨Φ, tb⟩ x)
    (hpre : ∀ σ' ∈ ((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place)).take d,
      σ' ∈ gv ∧ ∃ x, MayOut w σ' x) :
    AStepErrRead w gv ⟨Φ, .lookup tb ks⟩ ⟨Φ, e⟩ := by
  have hek : e ∈ ks := (lookupKeys_mem Φ ks e).mp (List.mem_of_getElem? hd)
  obtain ⟨pk, rest, hks, hepk⟩ := split_first hek
  have hbefore := lookupKeys_before Φ hd hks hepk
  have hps : lookupPs Φ tb ks = (⟨Φ, tb⟩ : Place) :: (pk.map fun e => (⟨Φ, e⟩ : Place)) ++
      (⟨Φ, e⟩ : Place) :: rest.map fun e => (⟨Φ, e⟩ : Place) := by
    simp [lookupPs, hks]
  have hlen : ((⟨Φ, tb⟩ : Place) :: (pk.map fun e => (⟨Φ, e⟩ : Place))).length = pk.length + 1 := by
    simp
  have htake : (lookupPs Φ tb ks).take (pk.length + 1) =
      (⟨Φ, tb⟩ : Place) :: (pk.map fun e => (⟨Φ, e⟩ : Place)) := by
    rw [hps, ← hlen, List.take_left]
  refine lookup_errRead (k := pk.length + 1) ?_ ?_ ?_
  · rw [hps, ← hlen, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  · rw [htake]
    simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
    refine ⟨fun h => hσ (h ▸ htb), fun e' he' h => ?_⟩
    simp only [Place.mk.injEq, true_and] at h
    exact hepk (h ▸ he')
  · rw [htake]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨htb, htbo⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hr
      refine hpre _ ?_
      rw [← List.map_take]
      exact List.mem_map_of_mem (hbefore e' he')

variable {Φ : Ir.Frame} {tb : Expr} {ks : List Expr} {R : Place → ARec}

/-- **With a place read with no outcome, a branch of witnesses of `lookup`** has no step. -/
theorem lookup_wit_none (he : ∃ ρ ∈ lookupPs Φ tb ks, ∀ x, ¬ MayOut w ρ x) {m : Mode}
    {M' : Memo} {rs : List Place} {o' : Outcome} (hW : WitMemo w.ctx R m rs M')
    (hA : ∀ ρ ∈ rs, ARec.Rep w ρ (R ρ)) (hs : Step w.ctx M' ⟨Φ, .lookup tb ks⟩ rs o') : False := by
  obtain ⟨rfl, os', hg', -⟩ := (lookup_step_iff M' rs o').mp hs
  obtain ⟨ρ, hρ, hn⟩ := he
  obtain ⟨x', hx'⟩ := gets_mem_left hg' hρ
  obtain ⟨x, hx, -⟩ := witness_real (hA ρ hρ) w.ctx m (hW ρ hρ x' hx')
  exact hn x hx

/-- **The search in the mode `Pass` with a place read with no outcome**: it gathers nothing and
reads nothing, as the abstract step. -/
theorem lookup_search_empty_sets (he : ∃ ρ ∈ lookupPs Φ tb ks, ∀ x, ¬ MayOut w ρ x) {C : ARep}
    (hC : Exact (Clo (WitOut w R .pass ⟨Φ, .lookup tb ks⟩)) C) {rds : List Place}
    (hrds : ∀ ρ, ρ ∈ rds ↔ WitRead w R .pass ⟨Φ, .lookup tb ks⟩ ρ) :
    AStepSets w ⟨Φ, .lookup tb ks⟩ C rds :=
  astepSets_stepOut lookup_notGiven
    (exact_congr (clo_congr fun o =>
      ⟨fun h => by
          obtain ⟨-, _, _, hW, hA, hs, -⟩ := h
          exact (lookup_wit_none he hW hA hs).elim,
        fun ⟨M, rs, h, hV⟩ => (lookup_none he M rs o h hV).elim⟩) hC)
    (fun ρ => ⟨fun h => by
        obtain ⟨-, _, _, _, hW, hA, hs, -, -⟩ := (hrds ρ).mp h
        exact (lookup_wit_none he hW hA hs).elim,
      fun h => (lookup_reads_none he ρ h).elim⟩)

/-- A first missing place: every place before it is in the memo. -/
theorem firstMissing_split {M : Memo} {q : Place} : ∀ {rs : List Place},
    firstMissing M rs = some q → ∃ pre post, rs = pre ++ q :: post ∧ ∀ r ∈ pre, M r ≠ none
  | [], h => by simp [firstMissing] at h
  | r :: rs, h => by
    simp only [firstMissing] at h
    by_cases hr : M r = none
    · simp only [hr, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨[], rs, rfl, by simp⟩
    · simp only [hr, ↓reduceIte] at h
      obtain ⟨pre, post, rfl, hp⟩ := firstMissing_split h
      refine ⟨r :: pre, post, rfl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact hp x hx

/-- **A place the search of `lookup` misses** is not given and is the first place of the step that
a reachable node has not; the node has every place before it, each a witness of its set. -/
theorem lookup_missed_first {gv : List Place}
    (hTot : SearchTotal w.ctx ⟨Φ, .lookup tb ks⟩ (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩) [])
    {q : Place}
    (hmiss : Missed (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩)
      (fun gs => Reach (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩) gs ∧
        (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩ gs).IsLeaf) q) :
    q ∉ gv ∧ ∃ (Me : Memo) (pre post : List Place), WitMemo w.ctx R .pass gv Me ∧
      lookupPs Φ tb ks = pre ++ q :: post ∧ (∀ r ∈ pre, Me r ≠ none) ∧ Me q = none := by
  obtain ⟨gs, hr, hS, hq⟩ := (missed_iffF (F := []) (K := SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩)
    rfl q).mp hmiss
  obtain ⟨hWit, -⟩ := node_wit hr
  obtain ⟨M', rs', o', hext, hst, hdb⟩ := hTot gs hr
  have hex : ∃ x : Memo × List Place × Outcome, ExtOf (nodeEntries [] gs) x.1 ∧
      Step w.ctx x.1 ⟨Φ, .lookup tb ks⟩ x.2.1 x.2.2 ∧ x.2.2.DimBounded :=
    ⟨(M', rs', o'), hext, hst, hdb⟩
  unfold stepRes at hS
  rw [dite_eq_left hex] at hS
  obtain ⟨-, hst', -⟩ := Classical.choose_spec hex
  have hrs := ((lookup_step_iff _ _ _).mp hst').1
  rw [hrs] at hS
  have hfm : firstMissing (Memo.ofEntries (nodeEntries [] gs)) (lookupPs Φ tb ks) = some q := by
    revert hS
    cases firstMissing (Memo.ofEntries (nodeEntries [] gs)) (lookupPs Φ tb ks) with
    | none => intro h; cases h
    | some q' => intro h; cases h; rfl
  obtain ⟨-, hqn⟩ := firstMissing_some hfm
  obtain ⟨pre, post, hsplit, hpre⟩ := firstMissing_split hfm
  exact ⟨hq, _, pre, post, hWit, hsplit, hpre, hqn⟩

/-- **The search of `lookup` misses no place** when every place of the step is given. -/
theorem lookup_no_miss_all {gv : List Place}
    (hTot : SearchTotal w.ctx ⟨Φ, .lookup tb ks⟩ (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩) [])
    (hall : ∀ ρ ∈ lookupPs Φ tb ks, ρ ∈ gv) (q : Place) :
    ¬ Missed (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩)
      (fun gs => Reach (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩) gs ∧
        (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩ gs).IsLeaf) q := by
  intro hmiss
  obtain ⟨hq, -, pre, post, -, hsplit, -, -⟩ := lookup_missed_first hTot hmiss
  exact hq (hall q (by rw [hsplit]; simp))

/-- **The search of `lookup` misses no place** when the table is given and the distinct key places
are given up to one whose set has no outcome: a node needs the first place of the step it has not,
after which it has every earlier one; the empty one is before every key place not given, and a
node with it has a witness of it. -/
theorem lookup_no_miss {gv : List Place} (hA : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hTot : SearchTotal w.ctx ⟨Φ, .lookup tb ks⟩ (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩) [])
    (htb : (⟨Φ, tb⟩ : Place) ∈ gv) {m : Nat}
    (hin : ∀ σ ∈ ((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place)).take m, σ ∈ gv)
    (hemp : ∃ σ ∈ ((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place)).take m,
      ∀ x, ¬ MayOut w σ x) (q : Place) :
    ¬ Missed (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩)
      (fun gs => Reach (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩) gs ∧
        (SK w.ctx R gv .pass ⟨Φ, .lookup tb ks⟩ gs).IsLeaf) q := by
  intro hmiss
  obtain ⟨hq, Me, pre, post, hWit, hsplit, hpre, hqn⟩ := lookup_missed_first hTot hmiss
  cases pre with
  | nil =>
    simp only [lookupPs, List.nil_append, List.cons.injEq] at hsplit
    exact hq (hsplit.1 ▸ htb)
  | cons r pre' =>
    simp only [lookupPs, List.cons_append, List.cons.injEq] at hsplit
    obtain ⟨rfl, hks⟩ := hsplit
    obtain ⟨pk, rest', rfl, hpk, hrest⟩ := List.map_eq_append_iff.mp hks
    obtain ⟨e, rest, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp hrest
    have hepk : e ∉ pk := by
      intro h
      have : (⟨Φ, e⟩ : Place) ∈ pre' := hpk ▸ List.mem_map_of_mem h
      exact hpre _ (List.mem_cons_of_mem _ this) hqn
    obtain ⟨X, hX⟩ := lookupKeys_split Φ pk rest hepk
    obtain ⟨σ, hσm, hσn⟩ := hemp
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hσm
    have hsm : s < m := by
      have := (List.getElem?_eq_some_iff.mp hs).1
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take, ite_eq_left hsm, List.getElem?_map] at hs
    obtain ⟨eσ, heσ, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hjm : m ≤ (lookupKeys pk).1.length := by
      by_contra hlt
      push Not at hlt
      have hqin : (⟨Φ, e⟩ : Place) ∈ ((lookupKeys (pk ++ e :: rest)).1.map
          fun e => (⟨Φ, e⟩ : Place)).take m := by
        refine List.mem_iff_getElem?.mpr ⟨(lookupKeys pk).1.length, ?_⟩
        rw [List.getElem?_take, ite_eq_left hlt, List.getElem?_map, hX,
          List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
      exact hq (hin _ hqin)
    rw [hX, List.getElem?_append_left (by omega)] at heσ
    have heσpk : eσ ∈ pk := (lookupKeys_mem Φ pk eσ).mp (List.mem_of_getElem? heσ)
    have hσgv := hin _ hσm
    have hσpre : (⟨Φ, eσ⟩ : Place) ∈ pre' := hpk ▸ List.mem_map_of_mem heσpk
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp (hpre _ (List.mem_cons_of_mem _ hσpre))
    obtain ⟨x, hx, -⟩ := witness_real (hA _ hσgv) w.ctx .pass (hWit _ hσgv x' hx')
    exact hσn x hx

end Lemma.Link.QueryLists
