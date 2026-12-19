module

public import Proofs.Query.RustLists1Abs

/-! The abstract side of `find` of
`astep/lists.rs`, over the one list `v` of its list place.

The Rust looks at the conditions while every earlier one may be `false` (`fScan`, its `reps`), and
only those have records that it reads. Over them:

- `fScan_map`: their reps are `findPrefix` of the reps of all the conditions, so `find_reads`,
  `found_at` and `none_matches` over them are `findReads`, `foundAt`, `noneMatches` of all
  (`findReads_prefix`, `foundAt_prefix`).
- `earlier_scan`: every condition before `j` may be `false` exactly when its rep says so, when the
  records of the conditions looked at are exact.
- `FRust`: what the Rust joins, as a set of outcomes: what forcing an element that may be found
  gives, the violations of a condition below `findReads`, and that nothing matches.
- `frust_iff`: these are exactly the outcomes of `find` (`find_outcomes`). -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide RecordJoin

variable {w : Late.World}

/-- The conditions that `find` looks at (its `reps`): each while every earlier one may be
`false`. -/
def fScan (R : Place → ARec) : List Place → List Place
  | [] => []
  | ρ :: ps => ρ :: (if (R ρ).rep.mayBool false then fScan R ps else [])

theorem fScan_prefix (R : Place → ARec) : ∀ ps : List Place, fScan R ps <+: ps
  | [] => List.prefix_refl _
  | ρ :: ps => by
    simp only [fScan]
    split
    · exact (List.prefix_cons_inj ρ).mpr (fScan_prefix R ps)
    · exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩

theorem fScan_map (R : Place → ARec) : ∀ ps : List Place,
    (fScan R ps).map (fun ρ => (R ρ).rep) = findPrefix (ps.map fun ρ => (R ρ).rep)
  | [] => rfl
  | ρ :: ps => by
    simp only [fScan, List.map_cons, findPrefix]
    split <;> simp [fScan_map R ps]

theorem fScan_get {R : Place → ARec} {ps : List Place} {i : Nat}
    (hi : i < (fScan R ps).length) : (fScan R ps)[i]? = ps[i]? := by
  obtain ⟨t, ht⟩ := fScan_prefix R ps
  conv_rhs => rw [← ht]
  rw [List.getElem?_append_left hi]

/-- A condition every earlier one of which may be `false` is looked at. -/
theorem fScan_lt {R : Place → ARec} : ∀ {ps : List Place} {j : Nat}, j < ps.length →
    (∀ (i : Nat) ρ, i < j → ps[i]? = some ρ → (R ρ).rep.mayBool false = true) →
    j < (fScan R ps).length
  | [], _, hj, _ => by simp at hj
  | ρ :: ps, 0, _, _ => by simp [fScan]
  | ρ :: ps, j + 1, hj, h => by
    have h0 := h 0 ρ (by omega) rfl
    have ih := fScan_lt (R := R) (ps := ps) (j := j) (by simpa using hj)
      (fun i ρ' hi hρ' => h (i + 1) ρ' (by omega) (by simpa using hρ'))
    simp only [fScan, h0, ↓reduceIte, List.length_cons]
    omega

/-- **Every earlier condition may be `false`**, by the reps of the conditions looked at. -/
theorem earlier_scan {R : Place → ARec} {ps : List Place}
    (hA : ∀ ρ ∈ fScan R ps, Late.ARec.Rep w ρ (R ρ)) : ∀ j,
    (∀ (i : Nat) ρ, i < j → ps[i]? = some ρ → Late.MayOut w ρ (.val (.bool false))) ↔
      (∀ (i : Nat) ρ, i < j → ps[i]? = some ρ → (R ρ).rep.mayBool false = true)
  | 0 => by simp
  | j + 1 => by
    have ih := earlier_scan hA j
    have hmem : (∀ (i : Nat) ρ, i < j → ps[i]? = some ρ → (R ρ).rep.mayBool false = true) →
        ∀ ρ, ps[j]? = some ρ → Late.ARec.Rep w ρ (R ρ) := by
      intro h ρ hρ
      have hj : j < ps.length := (List.getElem?_eq_some_iff.mp hρ).1
      have hl := fScan_lt hj h
      exact hA ρ (List.mem_of_getElem? (by rw [fScan_get hl]; exact hρ))
    constructor
    · intro h i ρ hi hρ
      have hlow := ih.mp (fun i' ρ' hi' hρ' => h i' ρ' (by omega) hρ')
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hlow i ρ hi hρ
      · exact (rep_mayBool (hmem hlow ρ hρ) false).mpr (h i ρ (by omega) hρ)
    · intro h i ρ hi hρ
      have hlow : ∀ (i' : Nat) ρ', i' < j → ps[i']? = some ρ' → (R ρ').rep.mayBool false = true :=
        fun i' ρ' hi' hρ' => h i' ρ' (by omega) hρ'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih.mpr hlow i ρ hi hρ
      · exact (rep_mayBool (hmem hlow ρ hρ) false).mp (h i ρ (by omega) hρ)

theorem take_all_iff {ps : List Place} {f : Place → ARep} {j : Nat} :
    ((ps.map f).take j).all (ARep.mayBool false) = true ↔
      ∀ (i : Nat) ρ, i < j → ps[i]? = some ρ → (f ρ).mayBool false = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i ρ hi hρ
    have hil : i < ps.length := (List.getElem?_eq_some_iff.mp hρ).1
    refine h (f ρ) (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)
    rw [List.getElem?_take_of_lt hi, List.getElem?_map, hρ]
    rfl
  · intro h r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    have hil : i < j := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt hil, List.getElem?_map] at hi
    cases hρ : ps[i]? with
    | none => rw [hρ] at hi; cases hi
    | some ρ =>
      rw [hρ] at hi
      cases hi
      exact h i ρ hil hρ

/-! ## What the Rust joins -/

/-- Whether forcing an element may give an outcome (`forced_of` of `astep/lists.rs` is some): a
ready thunk, or a pending one whose place's rep is not empty. -/
def forcesB (R : Place → ARec) : Thunk → Bool
  | .ready _ => true
  | .pending e Ψ => !(R ⟨Ψ, e⟩).rep.isEmptyB

/-- What `find` of `astep/lists.rs` joins over a list of the elements `ts` whose conditions are at
the places `ps`, as a set of outcomes: what forcing an element that may be found gives, the
violations of a condition below `findReads`, and that nothing matches. -/
def FRust (w : Late.World) (R : Place → ARec) (Φ : Frame) (ts : List Thunk) (ps : List Place)
    (o : Outcome) : Prop :=
  (∃ j t, foundAt (ps.map fun ρ => (R ρ).rep) (ts.map (forcesB R)) j = true ∧ ts[j]? = some t ∧
      Late.ForceOut w t o) ∨
  (∃ j ρ, j < findReads (ps.map fun ρ => (R ρ).rep) (ts.map (forcesB R)) ∧ ps[j]? = some ρ ∧
      ViolOut w ρ o) ∨
  (o = w.ctx.raise Φ (.match_ []) ∧
    noneMatches (ps.map fun ρ => (R ρ).rep) (ts.map (forcesB R)) = true)

section Find

variable {Φ : Frame} {l cond : Expr} {v : Value} {ts : List Thunk}

theorem elementPlaces_get (op : Expr) (ts : List Thunk) (j : Nat) :
    (elementPlaces op Φ ts cond)[j]? = ts[j]?.map fun t => (⟨Φ.extend op t (j + 1), cond⟩ : Place) := by
  simp [elementPlaces, List.getElem?_mapIdx]

theorem elementPlaces_length (op : Expr) (ts : List Thunk) :
    (elementPlaces op Φ ts cond).length = ts.length := by
  simp [elementPlaces]

/-- **The outcomes of `find`** over the one list `v` of its list place are what the Rust joins, when
the records of the conditions it looks at are exact, and so are those of the places of the
elements it forces (`hF`). -/
theorem frust_iff {R : Place → ARec} (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hv : v.asList? = some ts) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hA : ∀ ρ ∈ fScan R (elementPlaces (.find l cond) Φ ts cond), Late.ARec.Rep w ρ (R ρ))
    (hF : ∀ j t e Ψ, j < (fScan R (elementPlaces (.find l cond) Φ ts cond)).length →
      ts[j]? = some t → t = .pending e Ψ →
      (R ⟨Φ.extend (.find l cond) t (j + 1), cond⟩).rep.mayBool true = true →
      Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) (o : Outcome) :
    (∃ M rs, Late.AStep w M ⟨Φ, .find l cond⟩ rs o ∧ Valid w M rs) ↔
      FRust w R Φ ts (elementPlaces (.find l cond) Φ ts cond) o := by
  set ps := elementPlaces (.find l cond) Φ ts cond with hps
  have hget := elementPlaces_get (Φ := Φ) (cond := cond) (.find l cond) ts
  have hlen : (ps.map fun ρ => (R ρ).rep).length = (ts.map (forcesB R)).length := by
    simp [hps, elementPlaces_length]
  have hE := earlier_scan (w := w) hA
  -- `Earlier` of `find_outcomes` by the places
  have hEar : ∀ j, Earlier w (.find l cond) Φ cond 1 ts j ↔
      ∀ (i : Nat) ρ, i < j → ps[i]? = some ρ → Late.MayOut w ρ (.val (.bool false)) := by
    intro j
    rw [earlier_one]
    constructor
    · intro h i ρ hi hρ
      rw [hget] at hρ
      cases ht : ts[i]? with
      | none => rw [ht] at hρ; cases hρ
      | some t =>
        rw [ht] at hρ
        cases hρ
        exact h i t hi ht
    · intro h i t hi ht
      exact h i _ hi (by rw [hget, ht]; rfl)
  -- the condition at `j` is looked at when every earlier one may be `false`
  have hlook : ∀ j t, ts[j]? = some t →
      (∀ (i : Nat) ρ, i < j → ps[i]? = some ρ → (R ρ).rep.mayBool false = true) →
      j < (fScan R ps).length ∧ Late.ARec.Rep w ⟨Φ.extend (.find l cond) t (j + 1), cond⟩
        (R ⟨Φ.extend (.find l cond) t (j + 1), cond⟩) := by
    intro j t ht h
    have hj : j < ps.length := by
      rw [hps, elementPlaces_length]
      exact (List.getElem?_eq_some_iff.mp ht).1
    have hl := fScan_lt hj h
    refine ⟨hl, hA _ (List.mem_of_getElem? (i := j) ?_)⟩
    rw [fScan_get hl, hget, ht]
    rfl
  -- whether an element looked at may be forced
  have hforce : ∀ j t, j < (fScan R ps).length → ts[j]? = some t →
      (R ⟨Φ.extend (.find l cond) t (j + 1), cond⟩).rep.mayBool true = true →
      (forcesB R t = true ↔ ∃ o, Late.ForceOut w t o) := by
    intro j t hl ht hb
    cases t with
    | ready u => exact ⟨fun _ => ⟨_, .ready⟩, fun _ => rfl⟩
    | pending e Ψ =>
      have hr := hF j _ e Ψ hl ht rfl hb
      simp only [forcesB, Bool.not_eq_true']
      rw [← Bool.not_eq_true, rep_isEmpty hr, not_not]
      exact ⟨fun ⟨o, ho⟩ => ⟨o, .pending ho⟩, fun ⟨o, ho⟩ => ⟨o, forceOut_pending_iff.mp ho⟩⟩
  rw [find_outcomes hpin hv hch o]
  unfold FRust
  refine or_congr ?_ (or_congr ?_ ?_)
  · constructor
    · rintro ⟨j, t, ht, he, htr, hfo⟩
      have hall := hE j |>.mp ((hEar j).mp he)
      obtain ⟨hl, hr⟩ := hlook j t ht hall
      have hb := (rep_mayBool hr true).mpr htr
      refine ⟨j, t, ?_, ht, hfo⟩
      unfold foundAt
      rw [Bool.and_eq_true, take_all_iff]
      refine ⟨hall, ?_⟩
      have hρ : ps[j]? = some ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ := by rw [hget, ht]; rfl
      rw [List.getElem?_map, hρ, List.getElem?_map, ht]
      simp only [Option.map_some, Bool.and_eq_true]
      exact ⟨hb, (hforce j t hl ht hb).mpr ⟨o, hfo⟩⟩
    · rintro ⟨j, t, hfd, ht, hfo⟩
      unfold foundAt at hfd
      rw [Bool.and_eq_true, take_all_iff] at hfd
      obtain ⟨hall, hm⟩ := hfd
      obtain ⟨hl, hr⟩ := hlook j t ht hall
      have hρ : ps[j]? = some ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ := by rw [hget, ht]; rfl
      rw [List.getElem?_map, hρ, List.getElem?_map, ht] at hm
      simp only [Option.map_some, Bool.and_eq_true] at hm
      exact ⟨j, t, ht, (hEar j).mpr ((hE j).mpr hall), (rep_mayBool hr true).mp hm.1, hfo⟩
  · constructor
    · rintro ⟨j, t, ht, he, ho, hn⟩
      have hall := hE j |>.mp ((hEar j).mp he)
      obtain ⟨hl, hr⟩ := hlook j t ht hall
      have hρ : ps[j]? = some ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ := by rw [hget, ht]; rfl
      have hmv := (rep_mayViolation hr).mpr ⟨o, ho, hn⟩
      refine ⟨j, _, ?_, hρ, ho, hn⟩
      refine (lt_findReads_viol _ _ j _ hlen (by rw [List.getElem?_map, hρ]; rfl) hmv).mpr ?_
      exact take_all_iff.mpr hall
    · rintro ⟨j, ρ, hj, hρ, ho, hn⟩
      have hρ' := hρ
      rw [hget] at hρ'
      obtain ⟨t, ht, rfl⟩ : ∃ t, ts[j]? = some t ∧
          (⟨Φ.extend (.find l cond) t (j + 1), cond⟩ : Place) = ρ := by
        cases h : ts[j]? with
        | none => rw [h] at hρ'; cases hρ'
        | some t => rw [h] at hρ'; exact ⟨t, rfl, Option.some.inj hρ'⟩
      -- below `findReads`, every earlier condition may be `false`
      have hall : ∀ (i : Nat) ρ', i < j → ps[i]? = some ρ' → (R ρ').rep.mayBool false = true := by
        have hfr : findReads (ps.map fun ρ => (R ρ).rep) (ts.map (forcesB R)) ≤
            (fScan R ps).length := by
          rw [← findReads_prefix _ _ hlen, ← fScan_map]
          exact (findReads_le _ _).trans (by simp)
        have hjl : j < (fScan R ps).length := by omega
        have hr := hA _ (List.mem_of_getElem? (i := j) (by rw [fScan_get hjl, hρ]))
        have hmv := (rep_mayViolation hr).mpr ⟨o, ho, hn⟩
        exact take_all_iff.mp
          ((lt_findReads_viol _ _ j _ hlen (by rw [List.getElem?_map, hρ]; rfl) hmv).mp hj)
      exact ⟨j, t, ht, (hEar j).mpr ((hE j).mpr hall), ho, hn⟩
  · refine and_congr_right fun _ => ?_
    rw [noneMatches_iff _ _ hlen, ← List.take_length (l := ps.map fun ρ => (R ρ).rep),
      take_all_iff, List.length_map, ← hE ps.length]
    constructor
    · intro h i ρ hi hρ
      rw [hget] at hρ
      cases ht : ts[i]? with
      | none => rw [ht] at hρ; cases hρ
      | some t =>
        rw [ht] at hρ
        cases hρ
        exact h i t ht
    · intro h j t ht
      have hj : j < ps.length := by
        rw [hps, elementPlaces_length]
        exact (List.getElem?_eq_some_iff.mp ht).1
      exact h j _ hj (by rw [hget, ht]; rfl)

end Find

end AbsStep

end Lemma.Ir
