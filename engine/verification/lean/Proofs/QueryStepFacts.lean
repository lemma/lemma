module
public import Proofs.ApplicationFirst
public import Proofs.Stability
public import Proofs.Explains
public import Proofs.ProvenanceTheorem
public import Proofs.FramesSited
public import Proofs.PlacedLaw
public import Proofs.QueryOwner

/-! Facts of the rules of places that do not involve the world of a query: what the pure parts of
the rules give and where the places they read are. Moved out of the simulation files
(`QuerySim*.lean`, `QueryPinned.lean`) so that the parts of the finite world (TS, R, F1, F2) do not
import the simulation. The names keep their namespaces. -/

@[expose] public section

namespace Lemma.Ir

open Classical

-- from QueryBasic
section
theorem Segment.eq_of_matches {s s' : Segment} (h : s ≠ .position 0) (hm : Segment.Matches s s') :
    s' = s := by
  cases s with
  | position j =>
    cases j with
    | zero => exact absurd rfl h
    | succ j => simp only [Segment.Matches] at hm; exact hm.symm
  | label l => simp only [Segment.Matches] at hm; exact hm.symm
  | application n => simp only [Segment.Matches] at hm; exact hm.symm
end

-- from QueryBasic
section
/-- A key without the position `0` matches only itself. -/
theorem Key.eq_of_matches {κ k : Key} (h : Segment.position 0 ∉ κ) (hm : Key.Matches κ k) :
    k = κ := by
  induction hm with
  | nil => rfl
  | @cons s s' κ k hs _ ih =>
    rw [Segment.eq_of_matches (fun he => h (he ▸ List.mem_cons_self)) hs,
      ih fun h' => h (List.mem_cons_of_mem _ h')]
end

-- from QueryBasic
section
theorem Outcome.raise_present_hasPresent (c : Ctx) (Φ : Frame) :
    (c.raise Φ .present).HasPresent :=
  ⟨_, List.mem_singleton_self _, rfl⟩
end

-- from QuerySimBasic
section
/-- A part after a key adds a row exactly when it is a position after a label. -/
theorem Key.rows_snoc (k : Key) (s : Segment) :
    Key.rows (k ++ [s]) = Key.rows k ∨
      ∃ q l j, k = q ++ [.label l] ∧ s = .position j ∧ Key.rows (k ++ [s]) = Key.rows k + 1 := by
  unfold Key.rows
  rw [List.reverse_append]
  cases s with
  | label l => left; simp [Segment.kind, Key.rowsRev]
  | application n => left; simp [Segment.kind, Key.rowsRev]
  | position j =>
    induction k using List.reverseRecOn with
    | nil => left; simp [Segment.kind, Key.rowsRev]
    | append_singleton q t _ =>
      cases t with
      | label l =>
        right
        refine ⟨q, l, j, rfl, rfl, ?_⟩
        simp [Segment.kind, Key.rowsRev]
      | application n => left; simp [Segment.kind, Key.rowsRev]
      | position i => left; simp [Segment.kind, Key.rowsRev]
end

-- from QuerySimBasic
section
/-- A key whose rows are all made by a request has as many rows as distinct keys of rows of at least
one row that the request gives, each shorter than the key. -/
theorem Key.rows_le_card {c : Ctx} : ∀ k : Key,
    (∀ q l j rest, k = q ++ [.label l, .position j] ++ rest →
      ∃ n, c.req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n) →
    ∃ S : Finset Key, k.rows ≤ S.card ∧ (∀ p ∈ S, ∃ n, c.req p = some (.rows n) ∧ 1 ≤ n) ∧
      ∀ p ∈ S, p.length < k.length := by
  intro k
  induction k using List.reverseRecOn with
  | nil => intro _; exact ⟨∅, by simp [Key.rows, Key.rowsRev], by simp, by simp⟩
  | append_singleton k0 s ih =>
    intro H
    obtain ⟨S, hc, hS, hl⟩ := ih fun q l j rest he => H q l j (rest ++ [s]) (by rw [he]; simp)
    have hl' : ∀ p ∈ S, p.length < (k0 ++ [s]).length := fun p hp => by
      have := hl p hp
      simp only [List.length_append, List.length_singleton]
      omega
    rcases Key.rows_snoc k0 s with he | ⟨q, l, j, rfl, rfl, he⟩
    · exact ⟨S, he ▸ hc, hS, hl'⟩
    · obtain ⟨n, hr, hj, hjn⟩ := H q l j [] (by simp)
      have hnot : q ++ [.label l] ∉ S := fun hm => by
        have := hl _ hm
        omega
      refine ⟨insert (q ++ [.label l]) S, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot, he]
        omega
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨n, hr, by omega⟩
        · exact hS p hp
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · simp
        · exact hl' p hp
end

-- from QuerySimBasic
section
/-- A key at a position of a row that a request accepted within `N` rows gives passes through at
most `N` rows. -/
theorem Ctx.Intake.rows_le {c : Ctx} {N : Nat} (hI : c.Intake N) {q : Key} {l n j : Nat}
    (hr : c.req (q ++ [.label l]) = some (.rows n)) (hj : 1 ≤ j) (hjn : j ≤ n) :
    Key.rows (q ++ [.label l, .position j]) ≤ N := by
  obtain ⟨S, hc, hS, -⟩ := Key.rows_le_card (c := c) (q ++ [.label l, .position j]) (by
    intro q' l' j' rest he
    rcases List.eq_nil_or_concat rest with rfl | ⟨rest0, x, rfl⟩
    · have he' : q ++ [.label l, .position j] = q' ++ [.label l', .position j'] := by simpa using he
      obtain ⟨rfl, h2⟩ := List.append_inj' he' rfl
      simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨n, hr, hj, hjn⟩
    · have he' : (q ++ [.label l]) ++ [.position j] =
          (q' ++ [.label l', .position j'] ++ rest0) ++ [x] := by simpa using he
      have hk := (List.append_inj' he' rfl).1
      exact hI.2.1 _ q' l' j' rest0 (by rw [hr]; simp) hk)
  obtain ⟨ks, hks, hsum⟩ := hI.2.2
  have hsub : S ⊆ ks := fun p hp => by
    obtain ⟨n', hr', -⟩ := hS p hp
    exact hks p (by rw [hr']; simp)
  calc Key.rows (q ++ [.label l, .position j]) ≤ S.card := hc
    _ = S.sum fun _ => 1 := by simp
    _ ≤ S.sum fun p => ((c.req p).map ReqVal.weight).getD 0 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨n', hr', h1⟩ := hS p hp
      simp [hr', ReqVal.weight, h1]
    _ ≤ ks.sum fun p => ((c.req p).map ReqVal.weight).getD 0 :=
      Finset.sum_le_sum_of_subset hsub
    _ ≤ N := hsum
end

-- from QuerySimBasic
section
namespace QuerySimBasic
/-- Every position of a key follows a label, by index. -/
def LabelIdx (k : Key) : Prop :=
  ∀ i j, k[i + 1]? = some (Segment.position j) → ∃ l, k[i]? = some (Segment.label l)
end QuerySimBasic
end

-- from QuerySimBasic
section
namespace QuerySimBasic
theorem labelIdx_app {p : Key} (h : LabelIdx p) (s : Segment) (hs : ∀ j, s ≠ .position j) :
    LabelIdx (p ++ [s]) := by
  intro i j hi
  rcases Nat.lt_or_ge (i + 1) p.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨l, hl⟩ := h i j hi
    exact ⟨l, by rw [List.getElem?_append_left (by omega)]; exact hl⟩
  · rw [List.getElem?_append_right hge] at hi
    obtain ⟨m, hm⟩ : ∃ m, i + 1 - p.length = m := ⟨_, rfl⟩
    rw [hm] at hi
    cases m with
    | zero => simp at hi; exact absurd hi (hs j)
    | succ m => simp at hi
end QuerySimBasic
end

-- from QuerySimBasic
section
namespace QuerySimBasic
theorem site_label {P : Program} {ev : Evidence} {p : Key} {d : Nat} (h : Site P ev p d) :
    Segment.position 0 ∉ p ∧ LabelIdx p := by
  induction h with
  | root => exact ⟨by simp, fun i j hi => by simp at hi⟩
  | @app p d n f args _ _ ih =>
    refine ⟨by simpa using ih.1, labelIdx_app ih.2 _ (fun j => by simp)⟩
  | @row p d l f j D m _ _ _ _ _ hj ih =>
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, Segment.position.injEq, reduceCtorEq,
        List.not_mem_nil, or_false, false_or, not_or]
      exact ⟨ih.1, by omega⟩
    · intro i j' hi
      rcases Nat.lt_or_ge (i + 1) p.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hi
        obtain ⟨l', hl⟩ := ih.2 i j' hi
        exact ⟨l', by rw [List.getElem?_append_left (by omega)]; exact hl⟩
      · rw [List.getElem?_append_right hge] at hi
        obtain ⟨m, hm⟩ : ∃ m, i + 1 - p.length = m := ⟨_, rfl⟩
        rw [hm] at hi
        match m, hm, hi with
        | 0, _, hi => simp at hi
        | 1, hm, _ =>
          refine ⟨l, ?_⟩
          rw [List.getElem?_append_right (by omega)]
          rw [show i - p.length = 0 by omega]
          rfl
        | m + 2, _, hi => simp at hi
end QuerySimBasic
end

-- from QuerySimBasic
section
namespace QuerySimBasic
theorem keyOf_site {c : Ctx} {k : Key} (h : c.evidence.KeyOf c.prog k) :
    ∃ p l d, k = p ++ [.label l] ∧ Site c.prog c.evidence p d := by
  obtain ⟨p, l, d, D, m, rfl, hs, -⟩ := h
  exact ⟨p, l, d, rfl, (Ctx.sitesRight c p d).mp hs⟩
end QuerySimBasic
end

-- from QuerySimBasic
section
open QuerySimBasic
/-- A key of a member that a request can supply has no position `0`, and every position in it
follows a label (sites are made of applications and rows). -/
theorem Evidence.KeyOf.no_zero {c : Ctx} {k : Key} (h : c.evidence.KeyOf c.prog k) :
    Segment.position 0 ∉ k := by
  obtain ⟨p, l, d, rfl, hs⟩ := keyOf_site h
  simpa using (site_label hs).1
end

-- from QuerySimBasic
section
theorem Value.Rigid.asList_none {v : Value} (h : v.Rigid) : v.asList? = none := by
  cases h with
  | scalar h => cases v <;> simp_all [view, Value.asList?]
  | range => rfl
end

-- from QuerySimBasic
section
open QuerySimBasic
theorem Value.Rigid.ne_inst {v : Value} (h : v.Rigid) (j : Instance) : v ≠ .inst j := by
  rintro rfl
  cases h with
  | scalar h => simp [view] at h
end

-- from QuerySimStepBasic
section
namespace QuerySimStepBasic
theorem combined_violation {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o) :
    ∃ S hS, o = .violation S hS := by
  unfold Outcome.combined violationOf at h
  split at h
  · cases h
  · cases h
    exact ⟨_, _, rfl⟩
end QuerySimStepBasic
end

-- from QuerySimStepStrict1
section
namespace QuerySimStepStrict
open QuerySimStepBasic
theorem memberOut_scalar {vs : List Value} {v : Value} (h : memberOut vs = some (.val v)) :
    v.Rigid := by
  unfold memberOut at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Outcome.val.injEq] at h
      subst h
      exact .scalar (by simp [view])
    · cases h
  · cases h
end QuerySimStepStrict
end

-- from QuerySimStepStrict2
section
namespace QuerySimStepStrict
open QuerySimStepBasic
theorem topOut_inv {c : Ctx} {Φ : Frame} {vs : List Value} {v : Value}
    (h : topOut c Φ vs = some (.val v)) :
    ∃ l q ts n, vs = [l, q] ∧ l.asList? = some ts ∧ v = .list (ts.take n) := by
  unfold topOut at h
  split at h
  · rename_i l q
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases hl : l.asList? with
    | none => rw [hl] at h; simp at h
    | some ts =>
      rw [hl] at h
      simp only [Option.map_some, Option.some.injEq] at h
      split at h
      · simp only [Outcome.val.injEq] at h
        exact ⟨l, q, ts, _, rfl, hl, h.symm⟩
      · simp [Ctx.raise] at h
  · cases h
end QuerySimStepStrict
end

-- from QuerySimStepStrict3
section
namespace QuerySimStepStrict
open QuerySimStepBasic
theorem numOf_view {v : Value} (h : (numOf v).isSome = true) : view v ≠ none := by
  cases v with
  | num q => simp [view]
  | amt q m => cases m <;> simp [view]
  | _ => simp [numOf] at h
end QuerySimStepStrict
end

-- from QuerySimStepStrict3
section
namespace QuerySimStepStrict
open QuerySimStepBasic
theorem numOf_rigid {v : Value} (h : (numOf v).isSome = true) : v.Rigid :=
  .scalar (numOf_view h)
theorem magnitude_rigid {v : Value} {q : ℝ} (h : v.magnitude = some q) : v.Rigid := by
  cases v with
  | num | radical => exact .scalar (by simp [view])
  | amt _ m => cases m <;> exact .scalar (by simp [view])
  | _ => simp [Value.magnitude, Value.countMagnitude] at h
end QuerySimStepStrict
end

-- from QuerySimStepStrict3
section
namespace QuerySimStepStrict
open QuerySimStepBasic
theorem unitOut_scalar {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {v : Value}
    (h : unitOut c Φ names exps dim vs = some (.val v)) :
    v.Rigid := by
  unfold unitOut at h
  cases hm : vs.mapM numOf with
  | none =>
    simp only [hm] at h
    split at h
    · rcases symbolicAmount_cases h with ⟨_,_,bad⟩ | ⟨w,eq,ht⟩
      · contradiction
      cases Outcome.val.inj eq
      cases v with
      | amt q m => exact .scalar (by cases m <;> simp [view])
      | radical => exact .scalar (by simp [view])
      | _ => exact False.elim ht
    · contradiction
  | some qs =>
    simp only [hm] at h
    split at h
    · cases hu : unitProduct 1 (qs.zip exps) with
      | ok p =>
        rw [hu] at h
        simp only [Option.some.injEq, Outcome.val.injEq] at h
        subst h
        exact .scalar (by simp [view])
      | error e =>
        rw [hu] at h
        simp [Ctx.raise] at h
    · cases h
end QuerySimStepStrict
end

-- from QuerySimStepList1
section
namespace QuerySimStepList
open QuerySimStepBasic
theorem elementPlaces_mem {op e : Expr} {Φ : Frame} {ts : List Thunk} {j : Nat} {t : Thunk}
    (ht : ts[j]? = some t) : (⟨Φ.extend op t (j + 1), e⟩ : Place) ∈ elementPlaces op Φ ts e := by
  apply List.mem_iff_getElem?.mpr
  exact ⟨j, by simp [elementPlaces, List.getElem?_mapIdx, ht]⟩
end QuerySimStepList
end

-- from QuerySimStepList1
section
namespace QuerySimStepList
open QuerySimStepBasic
/-- A flat value is rigid. -/
theorem flat_rigid : ∀ {v : Value}, v.Flat → v.Rigid
  | .bool _, _ => .scalar (by simp [view])
  | .num _, _ => .scalar (by simp [view])
  | .amt _ m, _ => by cases m <;> exact .scalar (by simp [view])
  | .radical _ _, _ => .scalar (by simp [view])
  | .text _, _ => .scalar (by simp [view])
  | .range _ _, h => .range (flat_rigid h.1) (flat_rigid h.2)
  | .list _, h => by simp [Value.Flat] at h
  | .inst _, h => by simp [Value.Flat] at h
  | .keyed _, h => by simp [Value.Flat] at h
end QuerySimStepList
end

-- from QuerySimStepList1
section
namespace QuerySimStepList
open QuerySimStepBasic
theorem foldOut_flat {c : Ctx} {Φ : Frame} {op : Op} :
    ∀ (vs : List Value) (acc : Value) {v : Value}, acc.Flat →
      foldOut c Φ op acc vs = some (.val v) → v.Flat
  | [], acc, v, ha, h => by
    simp only [foldOut, Option.some.injEq, Outcome.val.injEq] at h
    subst h; exact ha
  | x :: xs, acc, v, _, h => by
    simp only [foldOut] at h
    split at h
    · rename_i r hr
      exact foldOut_flat xs r (primitiveFlat_flat _ _ _ _ hr) h
    · simp [Ctx.raise] at h
    · cases h
end QuerySimStepList
end

-- from QuerySimStepList1
section
namespace QuerySimStepList
open QuerySimStepBasic
theorem sumOut_scalar {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {v : Value}
    (h : sumOut c Φ ty vs = some (.val v)) : v.Rigid := by
  unfold sumOut at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  have hzf : z.Flat := by
    unfold zeroOf at hz
    split at hz <;> first | (simp only [Option.some.injEq] at hz; subst hz; trivial) | simp at hz
  exact flat_rigid (foldOut_flat vs z hzf h)
end QuerySimStepList
end

-- from QuerySimStepList1
section
namespace QuerySimStepList
open QuerySimStepBasic
/-- A product is a scalar, or the one element of its list. -/
theorem productOut_single {c : Ctx} {Φ : Frame} {vs : List Value} {v : Value}
    (h : productOut c Φ vs = some (.val v)) :
    v.Rigid ∨ vs = [v] := by
  cases vs with
  | nil => simp [productOut, Ctx.raise] at h
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [productOut, foldOut, Option.some.injEq, Outcome.val.injEq] at h
      subst h
      exact Or.inr rfl
    | cons y ys =>
      simp only [productOut, foldOut] at h
      split at h
      · rename_i r hr
        exact Or.inl (flat_rigid (foldOut_flat ys r (primitiveFlat_flat _ _ _ _ hr) h))
      · simp [Ctx.raise] at h
      · cases h
end QuerySimStepList
end

-- from QuerySimStepList3
section
namespace QuerySimStepList
open QuerySimStepBasic
theorem junction_scalar {b : Bool} {os : List Outcome} {o : Outcome}
    (h : junction b os = some o) : ∀ v, o = .val v → v.Rigid := by
  intro v hv
  subst hv
  unfold junction at h
  split_ifs at h
  · cases h; exact .scalar (by simp [view])
  · cases h; exact .scalar (by simp [view])
  · obtain ⟨S, hS, h'⟩ := combined_violation h
    cases h'
end QuerySimStepList
end

-- from QuerySimGiven1
section
namespace QuerySimGiven
/-- A key that a request that a plan accepts supplies has no position `0`. -/
theorem no_zero_of_req {c : Ctx} (hI : ∃ N, c.Intake N) {k : Key} (h : c.req k ≠ none) :
    Segment.position 0 ∉ k := by
  obtain ⟨N, hN⟩ := hI
  exact Evidence.KeyOf.no_zero (hN.1 k h)
end QuerySimGiven
end

-- from QuerySimGiven1
section
namespace QuerySimGiven
theorem pathMade_prefix {c : Ctx} {q p x : Key} (h : c.PathMade q) (hq : q = p ++ x) :
    c.PathMade p := by
  intro q' l j r e
  exact h q' l j (r ++ x) (by rw [hq, e]; simp)
end QuerySimGiven
end

-- from QuerySimGiven2
section
namespace QuerySimGiven
theorem raise_ne_val {c : Ctx} {Φ : Frame} {r : Requirement} {v : Value} :
    c.raise Φ r ≠ .val v := by
  simp [Ctx.raise]
end QuerySimGiven
end

-- from QuerySimGiven2
section
namespace QuerySimGiven
theorem InstanceAt.path_eq {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : i.path = q := by
  cases h with
  | root hq => subst hq; rfl
  | app _ _ _ hp _ => exact hp
  | row _ _ _ _ _ _ hp _ => exact hp
end QuerySimGiven
end

-- from QuerySimGiven2
section
namespace QuerySimGiven
open QuerySimGiven
theorem sizePlaces_mem {names : List (Nat × Nat)} {os : List Outcome} {r : Place}
    (h : r ∈ sizePlaces names os) : ∃ (k : Nat) (nm : Nat × Nat) (j : Instance),
      names[k]? = some nm ∧ os[k]? = some (.val (.inst j)) ∧
      r = (⟨j.sizeFrame, .sizeOf nm.1 nm.2⟩ : Place) := by
  unfold sizePlaces at h
  obtain ⟨⟨nm, o⟩, hp, hr⟩ := List.mem_filterMap.mp h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  rw [List.getElem?_zip_eq_some] at hk
  simp only at hr
  cases o with
  | violation S hS => simp at hr
  | val v =>
    cases v with
    | inst j =>
      simp only [Option.some.injEq] at hr
      exact ⟨k, nm, j, hk.1, hk.2, hr.symm⟩
    | _ => simp at hr
end QuerySimGiven
end

-- from QuerySimGiven2
section
namespace QuerySimGiven
open QuerySimGiven
/-- A rigid value: what a place may have out of nothing. -/
def Scalar (v : Value) : Prop := v.Rigid
end QuerySimGiven
end

-- from QuerySimGiven2
section
namespace QuerySimGiven
open QuerySimGiven
theorem suppliedOut_val {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {v : Value}
    (h : suppliedOut c Φ names n exps dim vs = some (.val v)) : Scalar v := by
  rcases suppliedOut_shape h with ⟨_,m,rfl⟩ | ⟨_,_,rfl⟩
  · exact .scalar (by cases m <;> simp [view])
  · exact .scalar (by simp [view])
end QuerySimGiven
end

-- from QuerySimGiven2
section
namespace QuerySimGiven
open QuerySimGiven
/-- A supplied value of an element type is rigid. -/
theorem ReadsSup.elem_rigid {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rr : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rr o) : (∃ e, T = .elem e) → ∀ v, o = .val v → Scalar v :=
  match h with
  | .wrong _ => fun _ v hv => absurd hv raise_ne_val
  | .bool => by rintro _ v ⟨⟩; exact .scalar (by simp [view])
  | .num _ => by rintro _ v ⟨⟩; exact .scalar (by simp [view])
  | .text _ => by rintro _ v ⟨⟩; exact .scalar (by simp [view])
  | .amount _ _ _ hso => by
    rintro _ v rfl
    obtain ⟨vs, -, hf⟩ := BoundProof.strict_val hso
    exact suppliedOut_val hf
  | .ratio _ hso => by
    rintro _ v rfl
    obtain ⟨r, hr, hm⟩ := Option.map_eq_some_iff.mp hso
    simp only [primOut, Option.map_eq_some_iff] at hr
    obtain ⟨res, hres, hrr⟩ := hr
    simp [Op.apply, view, exact, make] at hres
    split_ifs at hres with hfit
    · subst hres
      simp only at hrr
      subst hrr
      simp only [Outcome.val.injEq] at hm
      subst hm
      exact .scalar (by simp [view])
    · subst hres
      simp only at hrr
      subst hrr
      simp [Ctx.raise] at hm
  | .range _ ha hb hso => by
    have iha := ReadsSup.elem_rigid ha
    have ihb := ReadsSup.elem_rigid hb
    rintro _ v rfl
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    rcases vs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [rangeOut] at hf hos
    obtain ⟨rfl, rfl⟩ := hos
    subst hf
    have ha' := iha ⟨_, rfl⟩ a rfl
    have hb' := ihb ⟨_, rfl⟩ b rfl
    unfold orderedRange
    split
    · exact .range hb' ha'
    · exact .range ha' hb'
  | .list _ _ _ => by rintro ⟨e, he⟩; cases he
  | .rowsInst _ => by rintro ⟨e, he⟩; cases he
  | .rowsRow => by rintro ⟨e, he⟩; cases he
termination_by structural h
end QuerySimGiven
end

-- from QuerySimGiven2
section
namespace QuerySimGiven
open QuerySimGiven
/-- A supplied value of an element type is rigid. -/
theorem ReadsSup.elem_scalar {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} {rv : ReqVal} {rr : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm (.elem e) rv rr o) {v : Value} (ho : o = .val v) : Scalar v :=
  ReadsSup.elem_rigid h ⟨e, rfl⟩ v ho
end QuerySimGiven
end

-- from QuerySimGiven2
section
namespace QuerySimGiven
open QuerySimGiven
theorem ReadsItems.mem {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {items : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e items rs os) {o : Outcome} (ho : o ∈ os) :
    ∃ x rs', ReadsSup c M Φ i l Tm (.elem e) x rs' o := by
  induction items generalizing rs os with
  | nil => cases h; simp at ho
  | cons y ys ih =>
    cases h with
    | cons hx hr =>
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨_, _, hx⟩
      · exact ih hr ho
end QuerySimGiven
end

-- from QuerySimGiven2
section
namespace QuerySimGiven
open QuerySimGiven
/-- The rows that a request gives a list of instances of a definition. -/
def rowsOf (dd : Nat) (p : Key) (l n : Nat) : List Thunk :=
  (List.range n).map fun j => Thunk.ready (.inst (.mk dd (p ++ [.label l, .position (j + 1)]) []))
end QuerySimGiven
end

-- from QuerySimGiven2
section
namespace QuerySimGiven
open QuerySimGiven
/-- A supplied value is rigid, a list of rigid values, or rows. -/
theorem ReadsSup.out_cases {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rr : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rr o) {v : Value} (ho : o = .val v) :
    Scalar v ∨ (∃ ts, v = .list ts ∧ ∀ t ∈ ts, ∃ x, t = .ready x ∧ Scalar x) ∨
      ∃ n dd, rv = .rows n ∧ (T = .list (.inst {dd}) ∨ T = .list (.row dd)) ∧
        v = .list (rowsOf dd i.path l n) := by
  have h0 := h
  cases h with
  | wrong => exact absurd ho raise_ne_val
  | bool => exact Or.inl (ReadsSup.elem_scalar h0 ho)
  | num _ => exact Or.inl (ReadsSup.elem_scalar h0 ho)
  | text _ => exact Or.inl (ReadsSup.elem_scalar h0 ho)
  | amount _ _ _ _ => exact Or.inl (ReadsSup.elem_scalar h0 ho)
  | ratio _ _ => exact Or.inl (ReadsSup.elem_scalar h0 ho)
  | range _ _ _ _ => exact Or.inl (ReadsSup.elem_scalar h0 ho)
  | list _ hi hso =>
    subst ho
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
    simp only [Option.some.injEq, Outcome.val.injEq] at hf
    subst hf
    refine Or.inr (Or.inl ⟨_, rfl, fun t ht => ?_⟩)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have hxo : Outcome.val x ∈ vs.map Outcome.val := List.mem_map_of_mem hx
    rw [← hos] at hxo
    obtain ⟨y, rs', hy⟩ := ReadsItems.mem hi hxo
    exact ⟨x, rfl, ReadsSup.elem_scalar hy rfl⟩
  | rowsInst hS =>
    subst hS
    cases ho
    exact Or.inr (Or.inr ⟨_, _, rfl, Or.inl rfl, rfl⟩)
  | rowsRow =>
    cases ho
    exact Or.inr (Or.inr ⟨_, _, rfl, Or.inr rfl, rfl⟩)
end QuerySimGiven
end

-- from QuerySimGiven3
section
namespace QuerySimGiven
theorem application_apply {c : Ctx} {d n : Nat} {l : Option Nat} {e : Expr}
    (h : c.evidence.application d n = some (l, e)) : ∃ f args, e = .apply f n args := by
  exact (Program.application_apply h).2
end QuerySimGiven
end

-- from QuerySimGiven3
section
namespace QuerySimGiven
/-- A member with a `given` expression, in a definition of a planned program, is the `given` of its
own label. -/
theorem given_label {P : Program} {A : Annotations} {L : Limits} (hP : Planned P A L) {d l : Nat}
    {D : Definition} {m : MemberDecl} (hD : P.definitions[d]? = some D)
    (hm : D.member l = some m) (hg : m.expr.IsGiven) : ∃ fb, m.expr = .given l fb := by
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  obtain ⟨l2, fb, hexp⟩ : ∃ l2 fb, m.expr = .given l2 fb := by
    revert hg
    cases hx : m.expr <;> simp [Expr.IsGiven]
  have hok := (hP.haccepted.htyped.2.2 d D hD).2.1 m hmem
  have hl2 : l2 = m.label := hok.2.2.2.2.2.1 l2 fb hexp
  exact ⟨fb, by rw [hexp, hl2, hlab]⟩
end QuerySimGiven
end

-- from QuerySimGiven3
section
namespace QuerySimGiven
theorem ReadsSup.rows_cases {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {n : Nat} {rr : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T (.rows n) rr o) :
    o = c.raise Φ (.shape Tm) ∨
      ∃ dd, (T = .list (.inst {dd}) ∨ T = .list (.row dd)) ∧
        o = .val (.list (rowsOf dd i.path l n)) := by
  cases h with
  | wrong => exact Or.inl rfl
  | rowsInst hS =>
    subst hS
    exact Or.inr ⟨_, Or.inl rfl, rfl⟩
  | rowsRow => exact Or.inr ⟨_, Or.inr rfl, rfl⟩
end QuerySimGiven
end

-- from QueryPinned
section
theorem strict_hasPresent {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (ho : strict os f = some o) {x : Outcome} (hx : x ∈ os) (hp : x.HasPresent) :
    o.HasPresent := by
  obtain ⟨s, hs, hreq⟩ := hp
  exact ⟨s, strict_final ⟨x, hx, hs⟩ ho, hreq⟩
end

end Lemma.Ir
