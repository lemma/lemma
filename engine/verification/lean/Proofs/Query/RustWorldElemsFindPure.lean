module
public import Proofs.Query.RustWorldElemsBase

/-! Part C9c of goal 5, run 2: the lists that `conditions`, `found_elements` and `find_elements`
(`world.rs`) build, against `foundIn` and `foundSrc` (QueryRecord.lean).

The Rust computes the conditions of `find` only up to the first that may not be `false`
(`findPrefix` of QueryAbsStepKeys.lean), and whether each element may be forced only up to there.
`foundIn` takes `foundAt` over the conditions of the whole list. **`foundIn_prefix`**: the two are
the same list. -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Record

/-! ## The conditions of `find` -/

/-- The reps of the conditions of `find` at `π` (condition `c`) over the elements `ts`, as `foundIn`
takes them. -/
def condReps (R : Place → ARec) (π : Place) (c : Expr) (ts : List Thunk) : List ARep :=
  ts.mapIdx fun k t => (R (condPlace π c t k)).rep

/-- The places that `conditions` finishes over the elements `ts`, against the reps `reps` of their
conditions: the condition place of each, and its place when pending and its condition may be
`true` (only there is whether it may be forced read: `found_at`, `find_completes`). -/
def condFinP (reps : List ARep) (π : Place) (c : Expr) (ts : List Thunk) : List Place :=
  (ts.mapIdx fun k t => condPlace π c t k ::
    (if reps[k]?.any (ARep.mayBool true) then (pendingPlace t).toList else [])).flatten

/-- The places that `conditions` finishes over the elements `ts`, against the map `R`. -/
def condFinL (R : Place → ARec) (π : Place) (c : Expr) (ts : List Thunk) : List Place :=
  condFinP (condReps R π c ts) π c ts

/-- Whether each element may be forced, as `conditions` sets it: read only where the condition may
be `true`, `true` elsewhere. -/
def maskF (reps : List ARep) (fs : List Bool) : List Bool :=
  List.zipWith (fun r f => !r.mayBool true || f) reps fs


/-- The places of the first `k` elements of `ts` that may be found, against the conditions `reps`
and whether each element may be forced (`fs`). -/
def foundUpTo (reps : List ARep) (fs : List Bool) (ts : List Thunk) (k : Nat) : List Place :=
  ((ts.take k).mapIdx fun i t => if foundAt reps fs i then pendingPlace t else none).filterMap id

theorem condReps_length (R : Place → ARec) (π : Place) (c : Expr) (ts : List Thunk) :
    (condReps R π c ts).length = ts.length := by
  simp [condReps]

theorem condReps_getElem? (R : Place → ARec) (π : Place) (c : Expr) (ts : List Thunk) (i : Nat) :
    (condReps R π c ts)[i]? = ts[i]?.map fun t => (R (condPlace π c t i)).rep := by
  simp [condReps, List.getElem?_mapIdx]

theorem condReps_take (R : Place → ARec) (π : Place) (c : Expr) (ts : List Thunk) (k : Nat) :
    condReps R π c (ts.take k) = (condReps R π c ts).take k := by
  apply List.ext_getElem?
  intro i
  rw [condReps_getElem?, List.getElem?_take, List.getElem?_take, condReps_getElem?]
  split <;> simp

theorem mem_condFinP {reps : List ARep} {π : Place} {c : Expr} {ts : List Thunk} {σ : Place} :
    σ ∈ condFinP reps π c ts ↔ ∃ i, ∃ h : i < ts.length,
      σ = condPlace π c ts[i] i ∨
        (reps[i]?.any (ARep.mayBool true) = true ∧ pendingPlace ts[i] = some σ) := by
  unfold condFinP
  simp only [List.mem_flatten, List.mem_mapIdx]
  constructor
  · rintro ⟨l, ⟨i, hi, rfl⟩, hσ⟩
    refine ⟨i, hi, ?_⟩
    rcases List.mem_cons.mp hσ with h | h
    · exact Or.inl h
    · right
      split at h
      · exact ⟨‹_›, by simpa using h⟩
      · cases h
  · rintro ⟨i, hi, h⟩
    refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩
    rcases h with h | ⟨hb, h⟩
    · exact List.mem_cons.mpr (Or.inl h)
    · refine List.mem_cons_of_mem _ ?_
      simp only [hb, ↓reduceIte]
      simpa using h

theorem mem_condFinP_take {reps : List ARep} {π : Place} {c : Expr} {ts : List Thunk} {k : Nat}
    {σ : Place} :
    σ ∈ condFinP reps π c (ts.take k) ↔ ∃ i, ∃ h : i < ts.length, i < k ∧
      (σ = condPlace π c ts[i] i ∨
        (reps[i]?.any (ARep.mayBool true) = true ∧ pendingPlace ts[i] = some σ)) := by
  rw [mem_condFinP]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [List.length_take] at hi
    refine ⟨i, by omega, by omega, ?_⟩
    simpa [List.getElem_take] using h
  · rintro ⟨i, hi, hik, h⟩
    refine ⟨i, by simp; omega, ?_⟩
    simpa [List.getElem_take] using h

theorem mem_condFinL {R : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk} {σ : Place} :
    σ ∈ condFinL R π c ts ↔ ∃ i, ∃ h : i < ts.length,
      σ = condPlace π c ts[i] i ∨
        ((R (condPlace π c ts[i] i)).rep.mayBool true = true ∧ pendingPlace ts[i] = some σ) := by
  unfold condFinL
  rw [mem_condFinP]
  refine exists_congr fun i => exists_congr fun hi => or_congr Iff.rfl ?_
  rw [condReps_getElem?, List.getElem?_eq_getElem hi]
  simp

theorem mem_condFinL_take {R : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk} {k : Nat}
    {σ : Place} :
    σ ∈ condFinL R π c (ts.take k) ↔ ∃ i, ∃ h : i < ts.length, i < k ∧
      (σ = condPlace π c ts[i] i ∨
        ((R (condPlace π c ts[i] i)).rep.mayBool true = true ∧ pendingPlace ts[i] = some σ)) := by
  rw [mem_condFinL]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [List.length_take] at hi
    refine ⟨i, by omega, by omega, ?_⟩
    simpa [List.getElem_take] using h
  · rintro ⟨i, hi, hik, h⟩
    refine ⟨i, by simp; omega, ?_⟩
    simpa [List.getElem_take] using h

theorem condFinL_take_mono {R : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk} {j k : Nat}
    (hjk : j ≤ k) {σ : Place} (h : σ ∈ condFinL R π c (ts.take j)) :
    σ ∈ condFinL R π c (ts.take k) := by
  obtain ⟨i, hi, hij, h⟩ := mem_condFinL_take.mp h
  exact mem_condFinL_take.mpr ⟨i, hi, by omega, h⟩

/-- `condFinL` over the first `k` elements is `condFinP` with the reps of those conditions. -/
theorem condFinL_take (R : Place → ARec) (π : Place) (c : Expr) (ts : List Thunk) (k : Nat) :
    condFinL R π c (ts.take k) = condFinP ((condReps R π c ts).take k) π c (ts.take k) := by
  unfold condFinL
  rw [condReps_take]

theorem mem_foundUpTo {reps : List ARep} {fs : List Bool} {ts : List Thunk} {k : Nat}
    {σ : Place} :
    σ ∈ foundUpTo reps fs ts k ↔ ∃ i, ∃ h : i < ts.length, i < k ∧ foundAt reps fs i = true ∧
      pendingPlace ts[i] = some σ := by
  unfold foundUpTo
  simp only [List.mem_filterMap, List.mem_mapIdx, id_eq, List.length_take]
  constructor
  · rintro ⟨o, ⟨i, hi, rfl⟩, ho⟩
    refine ⟨i, by omega, by omega, ?_⟩
    split at ho
    · exact ⟨‹_›, by simpa [List.getElem_take] using ho⟩
    · cases ho
  · rintro ⟨i, hi, hik, hf, hp⟩
    refine ⟨_, ⟨i, by omega, rfl⟩, ?_⟩
    simp only [hf, ↓reduceIte, List.getElem_take]
    exact hp

/-! ## The prefix of the conditions -/

theorem findPrefix_eq_take : ∀ rs : List ARep, findPrefix rs = rs.take (findPrefix rs).length
  | [] => rfl
  | r :: rs => by
    simp only [findPrefix]
    split
    · simp only [List.length_cons, List.take_succ_cons]
      rw [← findPrefix_eq_take rs]
    · simp

/-- Where the prefix stops before the end, one of its conditions may not be `false`. -/
theorem findPrefix_stop : ∀ rs : List ARep, (findPrefix rs).length < rs.length →
    ∃ i, ∃ h : i < rs.length, i < (findPrefix rs).length ∧ rs[i].mayBool false = false
  | [] => by simp
  | r :: rs => by
    intro hlt
    simp only [findPrefix] at hlt ⊢
    split at hlt
    · rename_i hb
      simp only [List.length_cons] at hlt
      obtain ⟨i, hi, hil, hf⟩ := findPrefix_stop rs (by omega)
      refine ⟨i + 1, by simp; omega, ?_, by simpa using hf⟩
      simp only [hb, ↓reduceIte, List.length_cons]
      omega
    · rename_i hb
      refine ⟨0, by simp, ?_, by simpa using hb⟩
      simp [hb]

/-- The prefix reaches one past `k` when the first `k` conditions may all be `false`. -/
theorem findPrefix_length_gt : ∀ (rs : List ARep) (k : Nat), (rs.take k).all (ARep.mayBool false) →
    k < rs.length → k < (findPrefix rs).length
  | [], _, _, hk => by simp at hk
  | r :: rs, 0, _, _ => by simp [findPrefix]
  | r :: rs, k + 1, h, hk => by
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h
    simp only [findPrefix, h.1, ↓reduceIte, List.length_cons]
    have := findPrefix_length_gt rs k h.2 (by simpa using hk)
    omega

/-- **The prefix where the Rust loop stops**: after `k` conditions, the first `k - 1` of which may
be `false`, either at the end or after one that may not be `false`. -/
theorem findPrefix_of_stop : ∀ (rs : List ARep) (k : Nat), k ≤ rs.length →
    (rs.take k).dropLast.all (ARep.mayBool false) →
    (k = rs.length ∨ (rs.take k).all (ARep.mayBool false) = false) →
    findPrefix rs = rs.take k
  | [], k, _, _, _ => by simp [findPrefix]
  | r :: rs, 0, _, _, hs => by simp at hs
  | r :: rs, k + 1, hk, hd, hs => by
    simp only [findPrefix, List.take_succ_cons]
    cases k with
    | zero =>
      rcases hs with hs | hs
      · have : rs = [] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons] at hs; omega)
        subst this
        simp [findPrefix]
      · have hb : r.mayBool false = false := by simpa using hs
        simp [hb]
    | succ k =>
      have hd' : r.mayBool false = true ∧ (rs.take (k + 1)).dropLast.all (ARep.mayBool false) := by
        rw [List.take_succ_cons, List.dropLast_cons_of_ne_nil (by
          intro h
          have := congrArg List.length h
          simp only [List.length_take, List.length_cons, List.length_nil] at this hk; omega)] at hd
        simpa using hd
      simp only [hd'.1, ↓reduceIte, List.cons.injEq, true_and]
      refine findPrefix_of_stop rs (k + 1) (by simpa using hk) hd'.2 ?_
      rcases hs with hs | hs
      · exact Or.inl (by simpa using hs)
      · right
        simpa [List.take_succ_cons, hd'.1] using hs

/-! ## `foundAt` over a prefix -/

theorem foundAt_take (rs : List ARep) (fs : List Bool) {m k : Nat} (hk : k < m) :
    foundAt (rs.take m) (fs.take m) k = foundAt rs fs k := by
  unfold foundAt
  rw [List.take_take, Nat.min_eq_left (by omega), List.getElem?_take_of_lt hk,
    List.getElem?_take_of_lt hk]

theorem foundAt_false_of {rs : List ARep} (fs : List Bool) {i k : Nat} (hik : i < k)
    (hi : i < rs.length) (hf : rs[i].mayBool false = false) : foundAt rs fs k = false := by
  unfold foundAt
  have : (rs.take k).all (ARep.mayBool false) = false := by
    rw [List.all_eq_false]
    exact ⟨rs[i], List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩, by simp [hf]⟩
  rw [this, Bool.false_and]

theorem foundUpTo_congr {a b : List ARep} {fa fb : List Bool} {ts : List Thunk} {k : Nat}
    (h : ∀ i < k, foundAt a fa i = foundAt b fb i) : foundUpTo a fa ts k = foundUpTo b fb ts k := by
  unfold foundUpTo
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_mapIdx]
  rw [h i (by simp at h1; omega)]

theorem foundUpTo_stop {reps : List ARep} {fs : List Bool} {ts : List Thunk} {k : Nat}
    (h : ∀ i, k ≤ i → i < ts.length → foundAt reps fs i = false) :
    foundUpTo reps fs ts ts.length = foundUpTo reps fs ts k := by
  by_cases hk : ts.length ≤ k
  · unfold foundUpTo
    rw [List.take_length, List.take_of_length_le hk]
  · unfold foundUpTo
    rw [List.take_length]
    conv_lhs => rw [← List.take_append_drop k ts]
    rw [List.mapIdx_append, List.filterMap_append]
    have hnil : ((ts.drop k).mapIdx fun i t =>
        if foundAt reps fs (i + (ts.take k).length) then pendingPlace t else none).filterMap id =
        [] := by
      rw [List.filterMap_eq_nil_iff]
      intro o ho
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ho
      simp only [List.length_drop] at hi
      rw [h (i + (ts.take k).length) (by simp; omega) (by simp; omega)]
      simp
    rw [hnil, List.append_nil]

/-- `foundIn` is `foundUpTo` over the whole list. -/
theorem foundIn_eq (R : Place → ARec) (π : Place) (c : Expr) (ts : List Thunk) :
    foundIn R π c ts = foundUpTo (condReps R π c ts) (ts.map (forcedB R)) ts ts.length := by
  unfold foundIn foundUpTo condReps
  rw [List.take_length]

/-- **`foundIn` over the prefix the Rust computes**: the conditions up to the first that may not be
`false` (`findPrefix`), whether each of those elements may be forced, and the elements up to there
give the same places as `foundIn` over the whole list. -/
theorem foundIn_prefix (R : Place → ARec) (π : Place) (c : Expr) (ts : List Thunk) :
    foundIn R π c ts = foundUpTo (findPrefix (condReps R π c ts))
      ((ts.map (forcedB R)).take (findPrefix (condReps R π c ts)).length) ts
      (findPrefix (condReps R π c ts)).length := by
  set rs := condReps R π c ts with hrs
  set m := (findPrefix rs).length with hm
  have hrl : rs.length = ts.length := condReps_length R π c ts
  have hml : m ≤ ts.length := hrl ▸ AbsStep.findPrefix_length_le rs
  rw [foundIn_eq, ← hrs]
  have hpre : findPrefix rs = rs.take m := findPrefix_eq_take rs
  rw [hpre]
  rw [foundUpTo_congr (b := rs) (fb := ts.map (forcedB R)) (fun i hi => foundAt_take _ _ hi)]
  refine foundUpTo_stop fun i hi hit => ?_
  have hlt : m < rs.length := by omega
  obtain ⟨j, hj, hjm, hf⟩ := findPrefix_stop rs hlt
  exact foundAt_false_of _ (by omega) hj hf

/-! ## Whether an element may be forced, read only where its condition may be `true` -/

theorem maskF_length (rs : List ARep) (fs : List Bool) :
    (maskF rs fs).length = min rs.length fs.length := by
  simp [maskF]

theorem maskF_append {rs1 rs2 : List ARep} {fs1 fs2 : List Bool} (h : rs1.length = fs1.length) :
    maskF (rs1 ++ rs2) (fs1 ++ fs2) = maskF rs1 fs1 ++ maskF rs2 fs2 := by
  unfold maskF
  exact List.zipWith_append h

/-- **`found_at` does not read whether an element may be forced where its condition may not be
`true`**: the mask of `conditions` gives the same answers. -/
theorem foundAt_maskF (rs : List ARep) (fs : List Bool) (k : Nat) :
    foundAt rs (maskF rs fs) k = foundAt rs fs k := by
  unfold foundAt maskF
  rw [List.getElem?_zipWith]
  cases rs[k]? <;> cases fs[k]? <;> simp
  rename_i r f
  cases r.mayBool true <;> simp

/-- **`find_completes` does not read it there either.** -/
theorem findCompletes_maskF : ∀ (rs : List ARep) (fs : List Bool),
    findCompletes rs (maskF rs fs) = findCompletes rs fs
  | [], _ => by simp [findCompletes]
  | _ :: _, [] => by simp [maskF, findCompletes]
  | r :: rs, f :: fs => by
    have ih := findCompletes_maskF rs fs
    simp only [maskF, List.zipWith_cons_cons] at ih ⊢
    simp only [findCompletes, ih]
    cases r.mayBool true <;> simp

/-- **Nor `findReads`.** -/
theorem findReads_maskF : ∀ (rs : List ARep) (fs : List Bool),
    findReads rs (maskF rs fs) = findReads rs fs
  | [], _ => by simp [findReads]
  | _ :: _, [] => by simp [maskF, findReads]
  | r :: rs, f :: fs => by
    have ih := findReads_maskF rs fs
    have hc := findCompletes_maskF (r :: rs) (f :: fs)
    simp only [maskF, List.zipWith_cons_cons] at ih hc ⊢
    simp only [findReads, ih, hc]

theorem foundUpTo_maskF (rs : List ARep) (fs : List Bool) (ts : List Thunk) (k : Nat) :
    foundUpTo rs (maskF rs fs) ts k = foundUpTo rs fs ts k :=
  foundUpTo_congr fun i _ => foundAt_maskF rs fs i

/-- A found element's condition may be `true`. -/
theorem foundAt_any {reps : List ARep} {fs : List Bool} {i : Nat} (hf : foundAt reps fs i = true) :
    reps[i]?.any (ARep.mayBool true) = true := by
  unfold foundAt at hf
  revert hf
  cases reps[i]? <;> cases fs[i]? <;> simp_all

/-- The places found among the first `k` elements are among the places `conditions` finishes
there: a found element's condition may be `true`. -/
theorem foundUpTo_sub {reps : List ARep} {fs : List Bool} {ts : List Thunk} {π : Place} {c : Expr}
    {k m : Nat} (hkm : k ≤ m) {σ : Place} (h : σ ∈ foundUpTo reps fs ts k) :
    σ ∈ condFinP reps π c (ts.take m) := by
  obtain ⟨i, hi, hik, hf, hp⟩ := mem_foundUpTo.mp h
  exact mem_condFinP_take.mpr ⟨i, hi, by omega, Or.inr ⟨foundAt_any hf, hp⟩⟩

end Lemma.Link.QueryWorld
