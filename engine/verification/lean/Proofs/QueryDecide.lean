module
public import Proofs.QueryFamily
public import Proofs.PrimitiveDefined

/-! G7 (design q5, revision 3, L.5; proof plan B1): the decisions of `QueryAbs.lean` over one
concrete list or table are exact against the world.

The reps are records exact for their places (`ARec.Rep`). The conditions of a list operator over
one concrete list are at distinct places (their positions differ), so one memo chooses one outcome
for each on its own.

- `rep_mayBool`, `rep_mayNot`, `rep_mayViolation`, `rep_isEmpty`: what one rep decides of the
  outcomes of its place.
- `junctionCompletes_iff`, `junctionReads_iff`: `GetJunction` over distinct places.
- `findCompletes_iff`, `findReads_iff`: `Finds` over the conditions of a list.
- `any_exact`, `all_exact`, `find_exact`: the reads of `any`, `all` and `find` over the one list
  of a place that is not `Top`, against `AStep` (`AStep.step` and `AStep.found`).
- `foundAt_iff`: the premises of `AStep.found` and `ElemFrom.found`.
- `lookupRow_iff`, `lookup_exact`: the rows that `lookup` over a concrete table may give, with one
  value per distinct key place (one candidate per `Top` place, `freeCandidate`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A rep with no outcome: `Rep::is_empty` of `table.rs`. -/
def ARep.isEmptyB : ARep → Bool
  | .plain f p => !f && p.isEmpty
  | _ => false

namespace Decide

open QueryDepthW Family

variable {w : World}

/-! ## Small facts -/

theorem rigid_bool (b : Bool) : (Value.bool b).Rigid := Value.Rigid.scalar (by simp [view])

theorem present_noValue {o : Outcome} (h : o.HasPresent) : o.NoValue := by
  intro v hv
  subst hv
  obtain ⟨s, hs, -⟩ := h
  simp [Outcome.sources] at hs

theorem noValue_isBool {o : Outcome} (h : o.NoValue) (b : Bool) : o.IsBool b = false := by
  cases o with
  | val v => exact absurd rfl (h v)
  | violation S hS => rfl

theorem isBool_true {o : Outcome} {b : Bool} (h : o.IsBool b = true) : o = .val (.bool b) := by
  cases o with
  | val v =>
    cases v <;> simp [Outcome.IsBool] at h
    subst h
    rfl
  | violation S hS => simp [Outcome.IsBool] at h

theorem rigid_isBool {v : Value} (h : ¬ v.Rigid) (b : Bool) : (Outcome.val v).IsBool b = false := by
  cases v with
  | bool x => exact absurd (rigid_bool x) h
  | _ => rfl

theorem listLike_not_rigid {v : Value} (h : v.IsListLike) : ¬ v.Rigid := by
  intro hr
  obtain ⟨ts, hts⟩ := h
  cases hr with
  | scalar hv => cases v <;> simp_all [view, Value.asList?]
  | range => simp [Value.asList?] at hts

theorem inst_not_rigid (j : Instance) : ¬ (Value.inst j).Rigid := by
  intro hr
  cases hr with
  | scalar hv => simp [view] at hv

/-! ## What one rep decides -/

section Rep

variable {ρ : Place} {a : ARec}

/-- A non-rigid value of a place whose rep is not `single` is one of its parts. -/
theorem rep_value_part (h : ARec.Rep w ρ a) {v : Value} (hv : ¬ v.Rigid) (ho : MayOut w ρ (.val v)) :
    (v.IsListLike ∧ a.rep.Lists w ρ v) ∨ (∃ j, v = .inst j ∧ j ∈ a.rep.parts.insts) ∨
      v ∈ a.rep.parts.other := by
  by_cases hl : v.IsListLike
  · exact Or.inl ⟨hl, (h.lists v hl).mp ho⟩
  by_cases hi : ∃ j, v = .inst j
  · obtain ⟨j, rfl⟩ := hi
    exact Or.inr (Or.inl ⟨j, rfl, (h.insts j).mp ho⟩)
  · refine Or.inr (Or.inr ((h.other v hv hl ?_).mp ho))
    intro j hj
    exact hi ⟨j, hj⟩

/-- The parts of a `plain` rep are outcomes of its place. -/
theorem rep_plain_parts (h : ARec.Rep w ρ a) {f : Bool} {p : AParts} (hr : a.rep = .plain f p)
    (hne : p.isEmpty = false) : ∃ v, MayOut w ρ (.val v) ∧ ¬ v.Rigid := by
  have hpar : a.rep.parts = p := by rw [hr]; rfl
  simp only [AParts.isEmpty, Bool.and_eq_false_iff, List.isEmpty_eq_false_iff] at hne
  rcases hne with (hne | hne) | hne
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
    have hll := h.listsLike v (by rw [hpar]; exact hv)
    refine ⟨v, (h.lists v hll).mpr ?_, listLike_not_rigid hll⟩
    rw [hr]
    exact hv
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨_, (h.insts j).mpr (by rw [hpar]; exact hj), inst_not_rigid j⟩
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
    have hk := h.otherKind v (by rw [hpar]; exact hv)
    exact ⟨v, (h.other v hk.1 hk.2.1 hk.2.2).mpr (by rw [hpar]; exact hv), hk.1⟩

/-- A value of a place whose rep is `plain f p` makes `p` not empty. -/
theorem rep_plain_value (h : ARec.Rep w ρ a) {f : Bool} {p : AParts} (hr : a.rep = .plain f p)
    {v : Value} (ho : MayOut w ρ (.val v)) : p.isEmpty = false := by
  have hpar : a.rep.parts = p := by rw [hr]; rfl
  have hv : ¬ v.Rigid := fun hv => (h.plain f p hr).1 v hv ho
  simp only [AParts.isEmpty, Bool.and_eq_false_iff, List.isEmpty_eq_false_iff]
  rcases rep_value_part h hv ho with ⟨-, hl⟩ | ⟨j, -, hj⟩ | ho
  · rw [hr] at hl
    exact Or.inl (Or.inl (List.ne_nil_of_mem hl))
  · rw [hpar] at hj
    exact Or.inl (Or.inr (List.ne_nil_of_mem hj))
  · rw [hpar] at ho
    exact Or.inr (List.ne_nil_of_mem ho)

/-- **`ARep.mayBool`** decides whether the place may be the boolean `b`. -/
theorem rep_mayBool (h : ARec.Rep w ρ a) (b : Bool) :
    a.rep.mayBool b = true ↔ MayOut w ρ (.val (.bool b)) := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · obtain ⟨o, ho, hp⟩ := h.top.mp ⟨p, hr⟩
    simp only [ARep.mayBool, true_iff]
    exact MayOut.free ho hp (fun v hv => by cases hv; exact rigid_bool b)
  · rw [(h.single r hr).2]
    cases r with
    | bool x => cases x <;> cases b <;> simp [ARep.mayBool]
    | _ => simp [ARep.mayBool]
  · simp only [ARep.mayBool, Bool.false_eq_true, false_iff]
    exact (h.plain f p hr).1 _ (rigid_bool b)

/-- **`ARep.mayNot`** decides whether the place may have an outcome that is not the boolean `b`
(`GetJunction.next`). -/
theorem rep_mayNot (h : ARec.Rep w ρ a) (b : Bool) :
    a.rep.mayNot b = true ↔ ∃ o, MayOut w ρ o ∧ o.IsBool b = false := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · obtain ⟨o, ho, hp⟩ := h.top.mp ⟨p, hr⟩
    simp only [ARep.mayNot, true_iff]
    exact ⟨o, ho, noValue_isBool (present_noValue hp) b⟩
  · have hs := (h.single r hr).2
    constructor
    · intro hm
      refine ⟨.val r, (hs _).mpr rfl, ?_⟩
      cases r <;> simp_all [ARep.mayNot, Outcome.IsBool]
    · rintro ⟨o, ho, hb⟩
      rw [(hs o).mp ho] at hb
      cases r <;> simp_all [ARep.mayNot, Outcome.IsBool]
  · simp only [ARep.mayNot, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro (hf | hp)
      · obtain ⟨o, ho, hn⟩ := (h.plain f p hr).2.mpr hf
        exact ⟨o, ho, noValue_isBool hn b⟩
      · obtain ⟨v, ho, hv⟩ := rep_plain_parts h hr hp
        exact ⟨_, ho, rigid_isBool hv b⟩
    · rintro ⟨o, ho, -⟩
      cases o with
      | val v => exact Or.inr (rep_plain_value h hr ho)
      | violation S hS =>
        exact Or.inl ((h.plain f p hr).2.mp ⟨_, ho, Outcome.NoValue.violation⟩)

/-- **`ARep.mayViolation`** decides whether the place may have an outcome with no value
(`Finds.other`). -/
theorem rep_mayViolation (h : ARec.Rep w ρ a) :
    a.rep.mayViolation = true ↔ ∃ o, MayOut w ρ o ∧ o.NoValue := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · obtain ⟨o, ho, hp⟩ := h.top.mp ⟨p, hr⟩
    simp only [ARep.mayViolation, true_iff]
    exact ⟨o, ho, present_noValue hp⟩
  · simp only [ARep.mayViolation, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro o ho hn
    exact hn r ((h.single r hr).2 o |>.mp ho)
  · exact (h.plain f p hr).2.symm

/-- **`ARep.isEmptyB`** decides whether the place has no outcome. -/
theorem rep_isEmpty (h : ARec.Rep w ρ a) :
    a.rep.isEmptyB = true ↔ ¬ ∃ o, MayOut w ρ o := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · obtain ⟨o, ho, -⟩ := h.top.mp ⟨p, hr⟩
    simp only [ARep.isEmptyB, Bool.false_eq_true, false_iff, not_not]
    exact ⟨o, ho⟩
  · simp only [ARep.isEmptyB, Bool.false_eq_true, false_iff, not_not]
    exact ⟨_, ((h.single r hr).2 _).mpr rfl⟩
  · simp only [ARep.isEmptyB, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hf, hp⟩ ⟨o, ho⟩
      cases o with
      | val v => rw [rep_plain_value h hr ho] at hp; cases hp
      | violation S hS =>
        rw [(h.plain f p hr).2.mp ⟨_, ho, Outcome.NoValue.violation⟩] at hf
        cases hf
    · intro hn
      refine ⟨?_, ?_⟩
      · cases hf : f
        · rfl
        · obtain ⟨o, ho, -⟩ := (h.plain f p hr).2.mpr hf
          exact absurd ⟨o, ho⟩ hn
      · cases hp : p.isEmpty
        · obtain ⟨v, ho, -⟩ := rep_plain_parts h hr hp
          exact absurd ⟨_, ho⟩ hn
        · rfl

end Rep

/-! ## Memos -/

/-- The memo `M` with the outcome `o` at `ρ`. -/
noncomputable def setM (M : Memo) (ρ : Place) (o : Outcome) : Memo :=
  fun r => if r = ρ then some o else M r

theorem setM_at (M : Memo) (ρ : Place) (o : Outcome) : setM M ρ o ρ = some o := by simp [setM]

theorem setM_ne {M : Memo} {ρ r : Place} (o : Outcome) (h : r ≠ ρ) : setM M ρ o r = M r := by
  simp [setM, h]

theorem valid_set {M : Memo} {rs : List Place} {ρ : Place} {o : Outcome} (hv : Valid w M rs)
    (ho : MayOut w ρ o) : Valid w (setM M ρ o) (ρ :: rs) := by
  intro r hr x hx
  by_cases h : r = ρ
  · subst h
    rw [setM_at] at hx
    cases hx
    exact ho
  · rw [setM_ne o h] at hx
    rcases List.mem_cons.mp hr with h' | h'
    · exact absurd h' h
    · exact hv r h' x hx

theorem valid_tail {M : Memo} {ρ : Place} {rs : List Place} (hv : Valid w M (ρ :: rs)) :
    Valid w M rs := fun r hr => hv r (List.mem_cons_of_mem _ hr)

theorem valid_sub {M : Memo} {rs rs' : List Place} (hv : Valid w M rs) (h : ∀ r ∈ rs', r ∈ rs) :
    Valid w M rs' := fun r hr => hv r (h r hr)

/-! ## Junctions over distinct places -/

section Junction

variable {b : Bool}

theorem gj_congr {M M' : Memo} : ∀ {ps rs : List Place} {os : List Outcome},
    GetJunction M b ps rs os → (∀ r ∈ ps, M' r = M r) → GetJunction M' b ps rs os
  | _, _, _, .nil, _ => .nil
  | _, _, _, .hit h hd, he => .hit ((he _ List.mem_cons_self).trans h) hd
  | _, _, _, .next h hd hr, he =>
    .next ((he _ List.mem_cons_self).trans h) hd
      (gj_congr hr fun r hr' => he r (List.mem_cons_of_mem _ hr'))

theorem gj_sub {M : Memo} : ∀ {ps rs : List Place} {os : List Outcome},
    GetJunction M b ps rs os → ∀ r ∈ rs, r ∈ ps
  | _, _, _, .nil, _, h => by simp at h
  | _, _, _, .hit _ _, _, h => by
    rw [List.mem_singleton.mp h]
    exact List.mem_cons_self
  | _, _, _, .next _ _ hr, r, h => by
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (gj_sub hr r h)

theorem gj_head {M : Memo} {ρ : Place} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b (ρ :: ps) rs os) : ρ ∈ rs := by
  cases h with
  | hit => exact List.mem_singleton_self _
  | next => exact List.mem_cons_self

/-- **`junctionCompletes`** decides whether a junction over distinct places with exact reps may
complete (`GetJunction`) with outcomes of the world. -/
theorem junctionCompletes_iff (b : Bool) : ∀ {ps : List Place} {ars : List ARec}, ps.Nodup →
    List.Forall₂ (ARec.Rep w) ps ars →
    (junctionCompletes b (ars.map (·.rep)) = true ↔
      ∃ M rs os, GetJunction M b ps rs os ∧ Valid w M rs)
  | [], [], _, .nil => by
    simp only [List.map_nil, junctionCompletes, true_iff]
    exact ⟨fun _ => none, [], [], .nil, fun r hr => by simp at hr⟩
  | ρ :: ps, a :: ars, hnd, .cons ha hr => by
    have hρ : ρ ∉ ps := (List.nodup_cons.mp hnd).1
    have ih := junctionCompletes_iff b (List.nodup_cons.mp hnd).2 hr
    simp only [List.map_cons, junctionCompletes, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (hb | ⟨hn, hc⟩)
      · have ho := (rep_mayBool ha b).mp hb
        refine ⟨setM (fun _ => none) ρ (.val (.bool b)), [ρ], [.val (.bool b)],
          .hit (setM_at _ _ _) (by simp [Outcome.IsBool]), ?_⟩
        intro r hr x hx
        rw [List.mem_singleton.mp hr, setM_at] at hx
        cases hx
        rw [List.mem_singleton.mp hr]
        exact ho
      · obtain ⟨o, ho, hob⟩ := (rep_mayNot ha b).mp hn
        obtain ⟨M, rs, os, hj, hv⟩ := ih.mp hc
        refine ⟨setM M ρ o, ρ :: rs, o :: os,
          .next (setM_at _ _ _) hob (gj_congr hj fun r hr' => setM_ne o (fun h => hρ (h ▸ hr'))),
          valid_set hv ho⟩
    · rintro ⟨M, rs, os, hj, hv⟩
      cases hj with
      | hit h hd =>
        left
        have := isBool_true hd
        subst this
        exact (rep_mayBool ha b).mpr (hv ρ List.mem_cons_self _ h)
      | next h hd hj' =>
        right
        exact ⟨(rep_mayNot ha b).mpr ⟨_, hv ρ List.mem_cons_self _ h, hd⟩,
          ih.mpr ⟨M, _, _, hj', valid_tail hv⟩⟩

/-- **`junctionReads`** counts the places that a junction over distinct places with exact reps may
read in a run that completes: the place at `k` is read in such a run exactly when
`k < junctionReads`. -/
theorem junctionReads_iff (b : Bool) : ∀ {ps : List Place} {ars : List ARec}, ps.Nodup →
    List.Forall₂ (ARec.Rep w) ps ars → ∀ k,
    (k < junctionReads b (ars.map (·.rep)) ↔
      ∃ M rs os ρ, GetJunction M b ps rs os ∧ Valid w M rs ∧ ps[k]? = some ρ ∧ ρ ∈ rs)
  | [], [], _, .nil, k => by
    simp [junctionReads]
  | ρ :: ps, a :: ars, hnd, .cons ha hr, k => by
    have hρ : ρ ∉ ps := (List.nodup_cons.mp hnd).1
    have hc := junctionCompletes_iff b hnd (.cons ha hr)
    have ih := junctionReads_iff b (List.nodup_cons.mp hnd).2 hr
    simp only [List.map_cons] at hc ⊢
    unfold junctionReads
    cases k with
    | zero =>
      constructor
      · intro hk
        by_cases h1 : junctionCompletes b (a.rep :: List.map (fun x => x.rep) ars) = true
        · obtain ⟨M, rs, os, hj, hv⟩ := hc.mp h1
          exact ⟨M, rs, os, ρ, hj, hv, rfl, gj_head hj⟩
        · simp [h1] at hk
      · rintro ⟨M, rs, os, ρ', hj, hv, -, -⟩
        simp only [hc.mpr ⟨M, rs, os, hj, hv⟩, ↓reduceIte]
        omega
    | succ k =>
      constructor
      · intro hk
        split_ifs at hk with h1 h2
        · obtain ⟨M, rs, os, ρ', hj, hv, hk', hm⟩ := (ih k).mp (by omega)
          obtain ⟨o, ho, hob⟩ := (rep_mayNot ha b).mp h2
          refine ⟨setM M ρ o, ρ :: rs, o :: os, ρ', .next (setM_at _ _ _) hob
            (gj_congr hj fun r hr' => setM_ne o (fun h => hρ (h ▸ hr'))), valid_set hv ho,
            by simpa using hk', List.mem_cons_of_mem _ hm⟩
        · omega
        · omega
      · rintro ⟨M, rs, os, ρ', hj, hv, hk', hm⟩
        have hk'' : ps[k]? = some ρ' := by simpa using hk'
        have hρ' : ρ' ∈ ps := List.mem_of_getElem? hk''
        simp only [hc.mpr ⟨M, rs, os, hj, hv⟩, ↓reduceIte]
        cases hj with
        | hit h hd =>
          rw [List.mem_singleton.mp hm] at hρ'
          exact absurd hρ' hρ
        | next h hd hj' =>
          rcases List.mem_cons.mp hm with he | hm'
          · rw [he] at hρ'
            exact absurd hρ' hρ
          · simp only [(rep_mayNot ha b).mpr ⟨_, hv ρ List.mem_cons_self _ h, hd⟩, ↓reduceIte]
            have := (ih k).mpr ⟨M, _, _, ρ', hj', valid_tail hv, hk'', hm'⟩
            omega

end Junction

/-! ## The conditions of a list -/

/-- The places of the condition `e` of the list operator `op` in the frame `Φ`, over the elements
`ts` from the position `k`: `elementPlaces` from `k`. -/
def condPlaces (op : Expr) (Φ : Frame) (e : Expr) : Nat → List Thunk → List Place
  | _, [] => []
  | k, t :: ts => ⟨Φ.extend op t k, e⟩ :: condPlaces op Φ e (k + 1) ts

section Conds

variable {op : Expr} {Φ : Frame} {e : Expr}

theorem mapIdx_condPlaces (op : Expr) (Φ : Frame) (e : Expr) : ∀ (k : Nat) (ts : List Thunk),
    ts.mapIdx (fun j t => (⟨Φ.extend op t (k + j), e⟩ : Place)) = condPlaces op Φ e k ts
  | _, [] => rfl
  | k, t :: ts => by
    rw [List.mapIdx_cons, condPlaces, ← mapIdx_condPlaces op Φ e (k + 1) ts]
    congr 1
    congr 1
    funext j t'
    congr 2
    omega

theorem elementPlaces_eq (op : Expr) (Φ : Frame) (ts : List Thunk) (e : Expr) :
    elementPlaces op Φ ts e = condPlaces op Φ e 1 ts := by
  rw [← mapIdx_condPlaces]
  unfold elementPlaces
  congr 1
  funext j t
  congr 2
  omega

theorem extend_bound (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).bound = ((t, j), op) :: Φ.bound := by
  cases Φ; rfl

theorem extend_pos {op' : Expr} {t t' : Thunk} {j j' : Nat}
    (h : Φ.extend op t j = Φ.extend op' t' j') : j = j' := by
  have := congrArg Frame.bound h
  simp only [extend_bound, List.cons.injEq, Prod.mk.injEq] at this
  exact this.1.1.2

theorem extend_ne (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) : Φ.extend op t j ≠ Φ := by
  intro h
  have := congrArg (fun f => f.bound.length) h
  simp at this

theorem condPlaces_mem : ∀ {k : Nat} {ts : List Thunk} {x : Place}, x ∈ condPlaces op Φ e k ts →
    ∃ t j, k ≤ j ∧ x = ⟨Φ.extend op t j, e⟩
  | _, [], _, h => by simp [condPlaces] at h
  | k, t :: ts, x, h => by
    rcases List.mem_cons.mp h with h | h
    · exact ⟨t, k, le_rfl, h⟩
    · obtain ⟨t', j, hj, hx⟩ := condPlaces_mem h
      exact ⟨t', j, by omega, hx⟩

theorem condPlaces_nodup : ∀ (k : Nat) (ts : List Thunk), (condPlaces op Φ e k ts).Nodup
  | _, [] => List.nodup_nil
  | k, t :: ts => by
    refine List.nodup_cons.mpr ⟨fun h => ?_, condPlaces_nodup (k + 1) ts⟩
    obtain ⟨t', j, hj, hx⟩ := condPlaces_mem h
    simp only [Place.mk.injEq, and_true] at hx
    have := extend_pos hx
    omega

theorem not_mem_condPlaces (l : Expr) {k : Nat} {ts : List Thunk} :
    (⟨Φ, l⟩ : Place) ∉ condPlaces op Φ e k ts := by
  intro h
  obtain ⟨t, j, -, hx⟩ := condPlaces_mem h
  simp only [Place.mk.injEq] at hx
  exact extend_ne Φ op t j hx.1.symm

theorem condPlaces_get : ∀ (k : Nat) (ts : List Thunk) (i : Nat),
    (condPlaces op Φ e k ts)[i]? = ts[i]?.map fun t => (⟨Φ.extend op t (k + i), e⟩ : Place)
  | _, [], _ => by simp [condPlaces]
  | k, t :: ts, 0 => by simp [condPlaces]
  | k, t :: ts, i + 1 => by
    simp only [condPlaces, List.getElem?_cons_succ]
    rw [condPlaces_get (k + 1) ts i]
    congr 1
    funext t'
    congr 2
    omega

theorem condPlaces_take : ∀ (k : Nat) (ts : List Thunk) (n : Nat),
    condPlaces op Φ e k (ts.take n) = (condPlaces op Φ e k ts).take n
  | _, [], n => by simp [condPlaces]
  | k, t :: ts, 0 => by simp [condPlaces]
  | k, t :: ts, n + 1 => by
    simp only [List.take_succ_cons, condPlaces]
    rw [condPlaces_take (k + 1) ts n]

theorem condPlaces_length : ∀ (k : Nat) (ts : List Thunk), (condPlaces op Φ e k ts).length = ts.length
  | _, [] => rfl
  | k, t :: ts => by simp [condPlaces, condPlaces_length (k + 1) ts]

end Conds

/-! ## Forcing an element -/

section Forcing

theorem forces_reads {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome} (h : Forces M t rt o) :
    rt = t.reads := by
  cases h <;> rfl

theorem forces_defd {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome} (h : Forces M t rt o) :
    ∀ x ∈ rt, ∃ y, M x = some y := by
  cases h with
  | ready => simp
  | pending hm =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨_, hm⟩

theorem forces_some {M M' : Memo} {t : Thunk} {rt : List Place} {o : Outcome} (h : Forces M t rt o)
    (hd : ∀ x ∈ rt, ∃ y, M' x = some y) : ∃ o', Forces M' t rt o' := by
  cases h with
  | ready => exact ⟨_, .ready⟩
  | pending _ =>
    obtain ⟨y, hy⟩ := hd _ (List.mem_singleton_self _)
    exact ⟨y, .pending hy⟩

theorem forceOut_of_forces {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) (hv : Valid w M rt) : ForceOut w t o := by
  cases h with
  | ready => exact .ready
  | pending hm => exact .pending (hv _ (List.mem_singleton_self _) _ hm)

/-- A thunk that forces to an outcome of the world is forced by a memo of the world. -/
theorem forces_of_forceOut {t : Thunk} {o : Outcome} (h : ForceOut w t o) :
    ∃ M rt, Forces M t rt o ∧ Valid w M rt := by
  cases h with
  | ready => exact ⟨fun _ => none, [], .ready, fun r hr => by simp at hr⟩
  | @pending e Ψ o hm =>
    refine ⟨setM (fun _ => none) ⟨Ψ, e⟩ o, [⟨Ψ, e⟩], .pending (setM_at _ _ _), ?_⟩
    intro r hr x hx
    rw [List.mem_singleton.mp hr, setM_at] at hx
    cases hx
    rw [List.mem_singleton.mp hr]
    exact hm

end Forcing

/-! ## `find` over the conditions of a list -/

section Find

variable {c : Ctx} {op : Expr} {Φ : Frame} {cond : Expr}

theorem finds_defd {M : Memo} {k : Nat} {ts : List Thunk} {rs : List Place} {o : Outcome}
    (h : Finds c M op Φ cond k ts rs o) : ∀ x ∈ rs, ∃ y, M x = some y := by
  induction h with
  | nil => simp
  | isTrue hc hf =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, hc⟩
    · exact forces_defd hf x hx
  | isFalse hc _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, hc⟩
    · exact ih x hx
  | other hc _ =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨_, hc⟩

theorem finds_congr {M M' : Memo} {k : Nat} {ts : List Thunk} {rs : List Place} {o : Outcome}
    (h : Finds c M op Φ cond k ts rs o) (he : ∀ x ∈ condPlaces op Φ cond k ts, M' x = M x)
    (hd : ∀ x ∈ rs, ∃ y, M' x = some y) : ∃ o', Finds c M' op Φ cond k ts rs o' := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | isTrue hc hf =>
    obtain ⟨o', hf'⟩ := forces_some hf fun x hx => hd x (List.mem_cons_of_mem _ hx)
    exact ⟨o', .isTrue ((he _ List.mem_cons_self).trans hc) hf'⟩
  | isFalse hc _ ih =>
    obtain ⟨o', hr'⟩ := ih (fun x hx => he x (List.mem_cons_of_mem _ hx))
      (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    exact ⟨o', .isFalse ((he _ List.mem_cons_self).trans hc) hr'⟩
  | other hc hn => exact ⟨_, .other ((he _ List.mem_cons_self).trans hc) hn⟩

theorem finds_head {M : Memo} {k : Nat} {t : Thunk} {ts : List Thunk} {rs : List Place}
    {o : Outcome} (h : Finds c M op Φ cond k (t :: ts) rs o) : ⟨Φ.extend op t k, cond⟩ ∈ rs := by
  cases h with
  | isTrue => exact List.mem_cons_self
  | isFalse => exact List.mem_cons_self
  | other => exact List.mem_singleton_self _

/-- A run of `find` ends with no value, or at an element whose condition is `true` after
conditions that are `false`, forced. -/
theorem finds_shape {M : Memo} {k : Nat} {ts : List Thunk} {rs : List Place} {o : Outcome}
    (h : Finds c M op Φ cond k ts rs o) : o.NoValue ∨
      ∃ j t rt, ts[j]? = some t ∧
        (∀ j' t', j' < j → ts[j']? = some t' →
          M ⟨Φ.extend op t' (k + j'), cond⟩ = some (.val (.bool false))) ∧
        M ⟨Φ.extend op t (k + j), cond⟩ = some (.val (.bool true)) ∧ Forces M t rt o ∧
        rs = (condPlaces op Φ cond k ts).take (j + 1) ++ rt := by
  induction h with
  | nil => exact Or.inl Outcome.NoValue.violation
  | @isTrue k t rest rt o hc hf =>
    refine Or.inr ⟨0, t, rt, rfl, fun j' _ hj' => absurd hj' (Nat.not_lt_zero _), by simpa using hc,
      hf, by simp [condPlaces]⟩
  | @isFalse k t rest rs o hc _ ih =>
    rcases ih with hn | ⟨j, t', rt, hj, hf, ht, hft, hrs⟩
    · exact Or.inl hn
    · refine Or.inr ⟨j + 1, t', rt, by simpa using hj, ?_, by rw [← ht]; congr 3; omega, hft, ?_⟩
      · intro j' t'' hj' hj''
        cases j' with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj''
          subst hj''
          simpa using hc
        | succ j' =>
          rw [← hf j' t'' (by omega) (by simpa using hj'')]
          congr 3
          omega
      · rw [hrs]
        simp [condPlaces]
  | other _ hn => exact Or.inl hn

/-- **`findCompletes`** decides whether a `find` over the conditions of a list with exact reps,
the elements forced as `fs` says, may complete (`Finds`) with outcomes of the world. -/
theorem findCompletes_iff (c : Ctx) (op : Expr) (Φ : Frame) (cond : Expr) :
    ∀ (ts : List Thunk) (k : Nat) {ars : List ARec} {fs : List Bool},
    List.Forall₂ (ARec.Rep w) (condPlaces op Φ cond k ts) ars →
    List.Forall₂ (fun t f => f = true ↔ ∃ o, ForceOut w t o) ts fs →
    (findCompletes (ars.map (·.rep)) fs = true ↔
      ∃ M rs o, Finds c M op Φ cond k ts rs o ∧ Valid w M rs)
  | [], k, ars, fs, hr, hf => by
    rw [List.forall₂_nil_left_iff.mp hf, List.forall₂_nil_left_iff.mp hr]
    simp only [List.map_nil, findCompletes, true_iff]
    exact ⟨fun _ => none, [], _, .nil, fun r hr => by simp at hr⟩
  | t :: ts, k, ars, fs, hr, hf => by
    obtain ⟨a, ars', ha, hr', rfl⟩ := List.forall₂_cons_left_iff.mp hr
    obtain ⟨f, fs', hf0, hf', rfl⟩ := List.forall₂_cons_left_iff.mp hf
    have ih := findCompletes_iff c op Φ cond ts (k + 1) hr' hf'
    have hnd : (⟨Φ.extend op t k, cond⟩ : Place) ∉ condPlaces op Φ cond (k + 1) ts :=
      (List.nodup_cons.mp (condPlaces_nodup (op := op) (Φ := Φ) (e := cond) k (t :: ts))).1
    simp only [List.map_cons, findCompletes, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro ((⟨hb, hft⟩ | hv) | ⟨hb, hc⟩)
      · obtain ⟨o', ho'⟩ := hf0.mp hft
        obtain ⟨M0, rt, hF, hv0⟩ := forces_of_forceOut ho'
        have hb' := (rep_mayBool ha true).mp hb
        obtain ⟨o'', hF'⟩ := forces_some
          (M' := setM M0 ⟨Φ.extend op t k, cond⟩ (.val (.bool true))) hF fun x hx => by
          by_cases hx' : x = ⟨Φ.extend op t k, cond⟩
          · exact ⟨_, by rw [hx']; exact setM_at _ _ _⟩
          · obtain ⟨y, hy⟩ := forces_defd hF x hx
            exact ⟨y, by rw [setM_ne _ hx']; exact hy⟩
        exact ⟨_, _, o'', .isTrue (setM_at _ _ _) hF', valid_set hv0 hb'⟩
      · obtain ⟨o, ho, hn⟩ := (rep_mayViolation ha).mp hv
        refine ⟨setM (fun _ => none) ⟨Φ.extend op t k, cond⟩ o, _, o, .other (setM_at _ _ _) hn, ?_⟩
        have := valid_set (w := w) (M := fun _ => none) (rs := []) (fun r hr => by simp at hr) ho
        exact this
      · obtain ⟨M', rs', o', hF, hv⟩ := ih.mp hc
        have hb' := (rep_mayBool ha false).mp hb
        obtain ⟨o'', hF'⟩ := finds_congr (M' := setM M' ⟨Φ.extend op t k, cond⟩ (.val (.bool false)))
          hF (fun x hx => setM_ne _ (fun h => hnd (h ▸ hx))) (fun x hx => by
            by_cases hx' : x = ⟨Φ.extend op t k, cond⟩
            · exact ⟨_, by rw [hx']; exact setM_at _ _ _⟩
            · obtain ⟨y, hy⟩ := finds_defd hF x hx
              exact ⟨y, by rw [setM_ne _ hx']; exact hy⟩)
        exact ⟨_, _, o'', .isFalse (setM_at _ _ _) hF', valid_set hv hb'⟩
    · rintro ⟨M, rs, o, hF, hv⟩
      cases hF with
      | isTrue hc hft =>
        left; left
        exact ⟨(rep_mayBool ha true).mpr (hv _ List.mem_cons_self _ hc),
          hf0.mpr ⟨_, forceOut_of_forces hft (valid_tail hv)⟩⟩
      | isFalse hc hr'' =>
        right
        exact ⟨(rep_mayBool ha false).mpr (hv _ List.mem_cons_self _ hc),
          ih.mpr ⟨M, _, _, hr'', valid_tail hv⟩⟩
      | other hc hn =>
        left; right
        exact (rep_mayViolation ha).mpr ⟨_, hv _ List.mem_cons_self _ hc, hn⟩

theorem foundAt_zero (r : ARep) (rs : List ARep) (f : Bool) (fs : List Bool) :
    foundAt (r :: rs) (f :: fs) 0 = (r.mayBool true && f) := by
  simp [foundAt]

theorem foundAt_succ (r : ARep) (rs : List ARep) (f : Bool) (fs : List Bool) (i : Nat) :
    foundAt (r :: rs) (f :: fs) (i + 1) = (r.mayBool false && foundAt rs fs i) := by
  simp only [foundAt, List.take_succ_cons, List.all_cons, List.getElem?_cons_succ, Bool.and_assoc]

theorem foundAt_nil (fs : List Bool) (i : Nat) : foundAt [] fs i = false := by
  simp [foundAt]

/-- An element that may be found is at a position whose condition may be read. -/
theorem foundAt_lt : ∀ (rs : List ARep) (fs : List Bool) (i : Nat), rs.length = fs.length →
    foundAt rs fs i = true → i < findReads rs fs
  | [], _, i, _, h => by rw [foundAt_nil] at h; cases h
  | r :: rs, [], i, hl, _ => by simp at hl
  | r :: rs, f :: fs, 0, _, h => by
    rw [foundAt_zero] at h
    simp only [findReads, findCompletes, h, Bool.true_or, ↓reduceIte]
    omega
  | r :: rs, f :: fs, i + 1, hl, h => by
    rw [foundAt_succ, Bool.and_eq_true] at h
    have ih := foundAt_lt rs fs i (by simpa using hl) h.2
    have hc : findCompletes rs fs = true := by
      cases rs with
      | nil => cases fs <;> simp [findCompletes]
      | cons r' rs' =>
        cases fs with
        | nil => simp [findCompletes]
        | cons f' fs' =>
          by_contra hn
          simp [findReads, hn] at ih
    simp only [findReads, findCompletes, h.1, hc, Bool.and_true, Bool.or_true, ↓reduceIte]
    omega

/-- **`findReads`** and **`foundAt`** give the places that a `find` over the conditions of a list
with exact reps may read in a run that completes: a condition at a position below `findReads`,
or a place that forcing an element that may be found reads. -/
theorem findReads_iff (c : Ctx) (op : Expr) (Φ : Frame) (cond : Expr) :
    ∀ (ts : List Thunk) (k : Nat) {ars : List ARec} {fs : List Bool},
    List.Forall₂ (ARec.Rep w) (condPlaces op Φ cond k ts) ars →
    List.Forall₂ (fun t f => f = true ↔ ∃ o, ForceOut w t o) ts fs → ∀ ρ,
    ((∃ M rs o, Finds c M op Φ cond k ts rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      (∃ i, i < findReads (ars.map (·.rep)) fs ∧ (condPlaces op Φ cond k ts)[i]? = some ρ) ∨
      ∃ i t, foundAt (ars.map (·.rep)) fs i = true ∧ ts[i]? = some t ∧ ρ ∈ t.reads)
  | [], k, ars, fs, hr, hf, ρ => by
    rw [List.forall₂_nil_left_iff.mp hf, List.forall₂_nil_left_iff.mp hr]
    simp only [List.map_nil, findReads, Nat.not_lt_zero, false_and, exists_false, foundAt_nil,
      Bool.false_eq_true, List.getElem?_nil, reduceCtorEq, and_false, or_self,
      iff_false, not_exists, not_and]
    intro M rs o hF _ hm
    cases hF
    simp at hm
  | t :: ts, k, ars, fs, hr, hf, ρ => by
    obtain ⟨a, ars', ha, hr', rfl⟩ := List.forall₂_cons_left_iff.mp hr
    obtain ⟨f, fs', hf0, hf', rfl⟩ := List.forall₂_cons_left_iff.mp hf
    have hlen : (ars'.map (·.rep)).length = fs'.length := by
      rw [List.length_map, ← hr'.length_eq, condPlaces_length, hf'.length_eq]
    have hcw := findCompletes_iff (w := w) c op Φ cond (t :: ts) k (.cons ha hr') (.cons hf0 hf')
    have hcr := findCompletes_iff (w := w) c op Φ cond ts (k + 1) hr' hf'
    have ih := findReads_iff c op Φ cond ts (k + 1) hr' hf' ρ
    have hnd : (⟨Φ.extend op t k, cond⟩ : Place) ∉ condPlaces op Φ cond (k + 1) ts :=
      (List.nodup_cons.mp (condPlaces_nodup (op := op) (Φ := Φ) (e := cond) k (t :: ts))).1
    simp only [List.map_cons] at hcw ⊢
    constructor
    · rintro ⟨M, rs, o, hF, hv, hm⟩
      have hC := hcw.mpr ⟨M, rs, o, hF, hv⟩
      cases hF with
      | isTrue hc hft =>
        rcases List.mem_cons.mp hm with rfl | hm
        · left
          refine ⟨0, ?_, by simp [condPlaces]⟩
          simp only [findReads, hC, ↓reduceIte]
          omega
        · right
          refine ⟨0, t, ?_, rfl, by rwa [← forces_reads hft]⟩
          rw [foundAt_zero, Bool.and_eq_true]
          exact ⟨(rep_mayBool ha true).mpr (hv _ List.mem_cons_self _ hc),
            hf0.mpr ⟨_, forceOut_of_forces hft (valid_tail hv)⟩⟩
      | isFalse hc hr'' =>
        have hb := (rep_mayBool ha false).mpr (hv _ List.mem_cons_self _ hc)
        rcases List.mem_cons.mp hm with rfl | hm
        · left
          refine ⟨0, ?_, by simp [condPlaces]⟩
          simp only [findReads, hC, ↓reduceIte]
          omega
        · rcases ih.mp ⟨M, _, _, hr'', valid_tail hv, hm⟩ with ⟨i, hi, hρ⟩ | ⟨i, t', hfa, ht', hρ⟩
          · left
            refine ⟨i + 1, ?_, by simpa [condPlaces] using hρ⟩
            simp only [findReads, hC, hb, ↓reduceIte]
            omega
          · right
            exact ⟨i + 1, t', by rw [foundAt_succ, hb, hfa]; rfl, by simpa using ht', hρ⟩
      | other hc hn =>
        rw [List.mem_singleton.mp hm]
        left
        refine ⟨0, ?_, by simp [condPlaces]⟩
        simp only [findReads, hC, ↓reduceIte]
        omega
    · rintro (⟨i, hi, hρ⟩ | ⟨i, t', hfa, ht', hρ⟩)
      · cases i with
        | zero =>
          have hC : findCompletes (a.rep :: List.map (fun x => x.rep) ars') (f :: fs') = true := by
            by_contra hn
            simp [findReads, hn] at hi
          obtain ⟨M, rs, o, hF, hv⟩ := hcw.mp hC
          refine ⟨M, rs, o, hF, hv, ?_⟩
          simp only [condPlaces, List.getElem?_cons_zero, Option.some.injEq] at hρ
          rw [← hρ]
          exact finds_head hF
        | succ i =>
          unfold findReads at hi
          split_ifs at hi with h1 h2
          · obtain ⟨M', rs', o', hF, hv, hm⟩ := ih.mpr (Or.inl ⟨i, by omega, by simpa [condPlaces] using hρ⟩)
            have hb' := (rep_mayBool ha false).mp h2
            obtain ⟨o'', hF'⟩ := finds_congr (M' := setM M' ⟨Φ.extend op t k, cond⟩ (.val (.bool false)))
              hF (fun x hx => setM_ne _ (fun h => hnd (h ▸ hx))) (fun x hx => by
                by_cases hx' : x = ⟨Φ.extend op t k, cond⟩
                · exact ⟨_, by rw [hx']; exact setM_at _ _ _⟩
                · obtain ⟨y, hy⟩ := finds_defd hF x hx
                  exact ⟨y, by rw [setM_ne _ hx']; exact hy⟩)
            exact ⟨_, _, o'', .isFalse (setM_at _ _ _) hF', valid_set hv hb',
              List.mem_cons_of_mem _ hm⟩
          · omega
          · omega
      · cases i with
        | zero =>
          rw [foundAt_zero, Bool.and_eq_true] at hfa
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ht'
          subst ht'
          obtain ⟨o', ho'⟩ := hf0.mp hfa.2
          obtain ⟨M0, rt, hF, hv0⟩ := forces_of_forceOut ho'
          have hb' := (rep_mayBool ha true).mp hfa.1
          obtain ⟨o'', hF'⟩ := forces_some
            (M' := setM M0 ⟨Φ.extend op t k, cond⟩ (.val (.bool true))) hF fun x hx => by
            by_cases hx' : x = ⟨Φ.extend op t k, cond⟩
            · exact ⟨_, by rw [hx']; exact setM_at _ _ _⟩
            · obtain ⟨y, hy⟩ := forces_defd hF x hx
              exact ⟨y, by rw [setM_ne _ hx']; exact hy⟩
          refine ⟨_, _, o'', .isTrue (setM_at _ _ _) hF', valid_set hv0 hb', ?_⟩
          rw [forces_reads hF]
          exact List.mem_cons_of_mem _ hρ
        | succ i =>
          rw [foundAt_succ, Bool.and_eq_true] at hfa
          obtain ⟨M', rs', o', hF, hv, hm⟩ := ih.mpr (Or.inr ⟨i, t', hfa.2, by simpa using ht', hρ⟩)
          have hb' := (rep_mayBool ha false).mp hfa.1
          obtain ⟨o'', hF'⟩ := finds_congr (M' := setM M' ⟨Φ.extend op t k, cond⟩ (.val (.bool false)))
            hF (fun x hx => setM_ne _ (fun h => hnd (h ▸ hx))) (fun x hx => by
              by_cases hx' : x = ⟨Φ.extend op t k, cond⟩
              · exact ⟨_, by rw [hx']; exact setM_at _ _ _⟩
              · obtain ⟨y, hy⟩ := finds_defd hF x hx
                exact ⟨y, by rw [setM_ne _ hx']; exact hy⟩)
          exact ⟨_, _, o'', .isFalse (setM_at _ _ _) hF', valid_set hv hb',
            List.mem_cons_of_mem _ hm⟩

/-- **`foundAt`** decides the premises of `AStep.found` and `ElemFrom.found` at the position `i`
of a list whose conditions, from the position `k`, have exact reps: every earlier condition may be
`false`, its own may be `true`, and the element may be forced. -/
theorem foundAt_iff (op : Expr) (Φ : Frame) (cond : Expr) :
    ∀ (ts : List Thunk) (k : Nat) {ars : List ARec} {fs : List Bool},
    List.Forall₂ (ARec.Rep w) (condPlaces op Φ cond k ts) ars →
    List.Forall₂ (fun t f => f = true ↔ ∃ o, ForceOut w t o) ts fs → ∀ i,
    (foundAt (ars.map (·.rep)) fs i = true ↔ ∃ t, ts[i]? = some t ∧
      (∀ i' t', i' < i → ts[i']? = some t' →
        MayOut w ⟨Φ.extend op t' (k + i'), cond⟩ (.val (.bool false))) ∧
      MayOut w ⟨Φ.extend op t (k + i), cond⟩ (.val (.bool true)) ∧ ∃ o, ForceOut w t o)
  | [], k, ars, fs, hr, hf, i => by
    rw [List.forall₂_nil_left_iff.mp hr]
    simp [foundAt_nil]
  | t :: ts, k, ars, fs, hr, hf, i => by
    obtain ⟨a, ars', ha, hr', rfl⟩ := List.forall₂_cons_left_iff.mp hr
    obtain ⟨f, fs', hf0, hf', rfl⟩ := List.forall₂_cons_left_iff.mp hf
    simp only [List.map_cons]
    cases i with
    | zero =>
      rw [foundAt_zero, Bool.and_eq_true, rep_mayBool ha true, hf0]
      constructor
      · rintro ⟨hb, ho⟩
        exact ⟨t, rfl, fun i' _ hi' => absurd hi' (Nat.not_lt_zero _), by simpa using hb, ho⟩
      · rintro ⟨t', ht', -, hb, ho⟩
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht'
        subst ht'
        exact ⟨by simpa using hb, ho⟩
    | succ i =>
      rw [foundAt_succ, Bool.and_eq_true, rep_mayBool ha false,
        foundAt_iff op Φ cond ts (k + 1) hr' hf' i]
      constructor
      · rintro ⟨hb, t', ht', hfs, htr, ho⟩
        refine ⟨t', by simpa using ht', ?_, by rw [← Nat.add_assoc, Nat.add_right_comm]; exact htr, ho⟩
        intro i' t'' hi' hi''
        cases i' with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi''
          subst hi''
          simpa using hb
        | succ i' =>
          have := hfs i' t'' (by omega) (by simpa using hi'')
          rwa [show k + 1 + i' = k + (i' + 1) by omega] at this
      · rintro ⟨t', ht', hfs, htr, ho⟩
        refine ⟨by simpa using hfs 0 t (by omega) rfl, t', by simpa using ht', ?_,
          by rw [show k + 1 + i = k + (i + 1) by omega]; exact htr, ho⟩
        intro i' t'' hi' hi''
        have := hfs (i' + 1) t'' (by omega) (by simpa using hi'')
        rwa [show k + (i' + 1) = k + 1 + i' by omega] at this

end Find

/-! ## `any`, `all` and `find` over the one list of a place that is not `Top` -/

section Lists

variable {Φ : Frame} {l cond : Expr} {v : Value} {ts : List Thunk}

theorem junction_some (b : Bool) (os : List Outcome) :
    ∃ o, junction b os = some o ∧ ∀ n, o.DepthLE n := by
  unfold junction
  by_cases h1 : os.any (Outcome.IsBool b) = true
  · simp only [h1, ↓reduceIte]
    exact ⟨_, rfl, fun n => Value.DepthLE.bool⟩
  · by_cases h2 : os.all Outcome.IsVal = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, fun n => Value.DepthLE.bool⟩
    · obtain ⟨x, hx, hxv⟩ : ∃ x ∈ os, ¬ x.IsVal = true := by simpa using h2
      cases x with
      | val => simp [Outcome.IsVal] at hxv
      | violation S hS =>
        have hne : os.flatMap Outcome.sources ≠ [] := by
          intro h
          obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hS
          have : s ∈ os.flatMap Outcome.sources := List.mem_flatMap.mpr ⟨_, hx, hs⟩
          rw [h] at this
          simp at this
        have hd : Sources.dedup (os.flatMap Outcome.sources) ≠ [] :=
          fun h => hne (Sources.dedup_eq_nil h)
        refine ⟨.violation _ hd, ?_, fun n => by simp [Outcome.DepthLE]⟩
        simp [h1, h2, Outcome.combined, violationOf, hd]

theorem not_element_of {Φ : Frame} {x : Expr} (h : ∀ k, x ≠ .binder k) :
    ¬ (⟨Φ, x⟩ : Place).IsElement := by
  rintro ⟨k, hk, -⟩
  exact h k hk

theorem notChanges_of {Φ : Frame} {x : Expr} (hb : x.bodyOp? = some (l, cond))
    (hch : ¬ w.Changes ⟨Φ, l⟩) :
    ∀ l' b', x.bodyOp? = some (l', b') → ¬ w.Changes ⟨Φ, l'⟩ := by
  intro l' b' h
  rw [hb] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  exact hch

/-- A junction over the conditions of a list, read with the list pinned: any or all of a list. -/
theorem junction_exact {π lp : Place} {b : Bool} {ps : List Place} {ars : List ARec}
    (hnd : ps.Nodup) (hr : List.Forall₂ (ARec.Rep w) ps ars)
    (hA : ∀ M rs os, GetJunction M b ps rs os → Valid w M rs →
      ∃ M' o, AStep w M' π (lp :: rs) o ∧ Valid w M' (lp :: rs))
    (hB : ∀ M rs o, AStep w M π rs o → Valid w M rs →
      ∃ rs' os, GetJunction M b ps rs' os ∧ rs = lp :: rs') :
    (junctionCompletes b (ars.map (·.rep)) = true ↔ ∃ M rs o, AStep w M π rs o ∧ Valid w M rs) ∧
    ∀ ρ, ((∃ M rs o, AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      junctionCompletes b (ars.map (·.rep)) = true ∧
        (ρ = lp ∨ ∃ k, k < junctionReads b (ars.map (·.rep)) ∧ ps[k]? = some ρ)) := by
  have hc := junctionCompletes_iff (w := w) b hnd hr
  have hk := junctionReads_iff (w := w) b hnd hr
  refine ⟨⟨fun h => ?_, fun ⟨M, rs, o, hA', hv⟩ => ?_⟩, fun ρ => ⟨?_, ?_⟩⟩
  · obtain ⟨M, rs, os, hj, hv⟩ := hc.mp h
    obtain ⟨M', o, hA', hv'⟩ := hA M rs os hj hv
    exact ⟨M', _, o, hA', hv'⟩
  · obtain ⟨rs', os, hj, rfl⟩ := hB M rs o hA' hv
    exact hc.mpr ⟨M, rs', os, hj, valid_tail hv⟩
  · rintro ⟨M, rs, o, hA', hv, hm⟩
    obtain ⟨rs', os, hj, rfl⟩ := hB M rs o hA' hv
    refine ⟨hc.mpr ⟨M, rs', os, hj, valid_tail hv⟩, ?_⟩
    rcases List.mem_cons.mp hm with h | h
    · exact Or.inl h
    · obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.mp (gj_sub hj ρ h)
      exact Or.inr ⟨k, (hk k).mpr ⟨M, rs', os, ρ, hj, valid_tail hv, hk', h⟩, hk'⟩
  · rintro ⟨hC, h | ⟨k, hlt, hk'⟩⟩
    · obtain ⟨M, rs, os, hj, hv⟩ := hc.mp hC
      obtain ⟨M', o, hA', hv'⟩ := hA M rs os hj hv
      exact ⟨M', _, o, hA', hv', h ▸ List.mem_cons_self⟩
    · obtain ⟨M, rs, os, ρ', hj, hv, hk'', hm⟩ := (hk k).mp hlt
      rw [hk'] at hk''
      cases hk''
      obtain ⟨M', o, hA', hv'⟩ := hA M rs os hj hv
      exact ⟨M', _, o, hA', hv', List.mem_cons_of_mem _ hm⟩

theorem elementPlaces_nodup (op : Expr) (Φ : Frame) (ts : List Thunk) (e : Expr) :
    (elementPlaces op Φ ts e).Nodup := by
  rw [elementPlaces_eq]
  exact condPlaces_nodup 1 ts

theorem not_mem_elementPlaces (op : Expr) (Φ : Frame) (ts : List Thunk) (e l : Expr) :
    (⟨Φ, l⟩ : Place) ∉ elementPlaces op Φ ts e := by
  rw [elementPlaces_eq]
  exact not_mem_condPlaces l

/-- A run of a junction over the conditions of the list `v` of `any` or `all`, with the list read
as `v`, is a run of the abstract step. -/
theorem junction_run {x : Expr} {b : Bool} {M : Memo} {rs : List Place} {os : List Outcome}
    (hx : (x = .any l cond ∧ b = true) ∨ (x = .all l cond ∧ b = false))
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hch : ¬ w.Changes ⟨Φ, l⟩) (hj : GetJunction M b (elementPlaces x Φ ts cond) rs os)
    (hvalid : Valid w M rs) :
    ∃ M' o, AStep w M' ⟨Φ, x⟩ (⟨Φ, l⟩ :: rs) o ∧ Valid w M' (⟨Φ, l⟩ :: rs) := by
  have hj' := gj_congr (M' := setM M ⟨Φ, l⟩ (.val v)) hj fun r hr =>
    setM_ne _ (fun h => not_mem_elementPlaces x Φ ts cond l (h ▸ hr))
  obtain ⟨o, ho, hd⟩ := junction_some b os
  refine ⟨_, o, ?_, valid_set hvalid ((hpin _).mpr rfl)⟩
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact AStep.step (Step.any (setM_at _ _ _) hv hj' ho)
      (not_element_of (by intro k h; cases h)) (notChanges_of rfl hch) (hd _)
  · exact AStep.step (Step.all (setM_at _ _ _) hv hj' ho)
      (not_element_of (by intro k h; cases h)) (notChanges_of rfl hch) (hd _)

theorem any_inv {M : Memo} {rs : List Place} {o : Outcome}
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hA : AStep w M ⟨Φ, .any l cond⟩ rs o) (hvalid : Valid w M rs) :
    ∃ rs' os, GetJunction M true (elementPlaces (.any l cond) Φ ts cond) rs' os ∧
      rs = ⟨Φ, l⟩ :: rs' := by
  cases hA with
  | step hs _ _ _ =>
    cases hs with
    | any hl hv' hj _ =>
      have := (hpin _).mp (hvalid _ List.mem_cons_self _ hl)
      cases this
      rw [hv] at hv'
      cases hv'
      exact ⟨_, _, hj, rfl⟩
    | anyNone hl hn => exact absurd ((hpin _).mp (hvalid _ List.mem_cons_self _ hl)) (hn v)
  | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

theorem all_inv {M : Memo} {rs : List Place} {o : Outcome}
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hA : AStep w M ⟨Φ, .all l cond⟩ rs o) (hvalid : Valid w M rs) :
    ∃ rs' os, GetJunction M false (elementPlaces (.all l cond) Φ ts cond) rs' os ∧
      rs = ⟨Φ, l⟩ :: rs' := by
  cases hA with
  | step hs _ _ _ =>
    cases hs with
    | all hl hv' hj _ =>
      have := (hpin _).mp (hvalid _ List.mem_cons_self _ hl)
      cases this
      rw [hv] at hv'
      cases hv'
      exact ⟨_, _, hj, rfl⟩
    | allNone hl hn => exact absurd ((hpin _).mp (hvalid _ List.mem_cons_self _ hl)) (hn v)
  | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-- **`any` over the one list `v` of a place that is not `Top`** (`hpin`): `junctionCompletes`
decides whether the abstract step has a run, and the places it may read are the list and the
conditions below `junctionReads`. -/
theorem any_exact {ars : List ARec} (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hv : v.asList? = some ts) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hr : List.Forall₂ (ARec.Rep w) (elementPlaces (.any l cond) Φ ts cond) ars) :
    (junctionCompletes true (ars.map (·.rep)) = true ↔
      ∃ M rs o, AStep w M ⟨Φ, .any l cond⟩ rs o ∧ Valid w M rs) ∧
    ∀ ρ, ((∃ M rs o, AStep w M ⟨Φ, .any l cond⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      junctionCompletes true (ars.map (·.rep)) = true ∧
        (ρ = ⟨Φ, l⟩ ∨ ∃ k, k < junctionReads true (ars.map (·.rep)) ∧
          (elementPlaces (.any l cond) Φ ts cond)[k]? = some ρ)) :=
  junction_exact (elementPlaces_nodup _ _ _ _) hr
    (fun _ _ _ hj hvalid => junction_run (Or.inl ⟨rfl, rfl⟩) hpin hv hch hj hvalid)
    (fun _ _ _ hA hvalid => any_inv hpin hv hA hvalid)

/-- **`all` over the one list `v` of a place that is not `Top`**, as `any_exact`. -/
theorem all_exact {ars : List ARec} (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hv : v.asList? = some ts) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hr : List.Forall₂ (ARec.Rep w) (elementPlaces (.all l cond) Φ ts cond) ars) :
    (junctionCompletes false (ars.map (·.rep)) = true ↔
      ∃ M rs o, AStep w M ⟨Φ, .all l cond⟩ rs o ∧ Valid w M rs) ∧
    ∀ ρ, ((∃ M rs o, AStep w M ⟨Φ, .all l cond⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      junctionCompletes false (ars.map (·.rep)) = true ∧
        (ρ = ⟨Φ, l⟩ ∨ ∃ k, k < junctionReads false (ars.map (·.rep)) ∧
          (elementPlaces (.all l cond) Φ ts cond)[k]? = some ρ)) :=
  junction_exact (elementPlaces_nodup _ _ _ _) hr
    (fun _ _ _ hj hvalid => junction_run (Or.inr ⟨rfl, rfl⟩) hpin hv hch hj hvalid)
    (fun _ _ _ hA hvalid => all_inv hpin hv hA hvalid)

end Lists

section FindLift

variable {Φ : Frame} {l cond : Expr} {v : Value} {ts : List Thunk}

theorem depth_noValue {o : Outcome} (h : o.NoValue) (n : Nat) : o.DepthLE n := by
  cases o with
  | val v => exact absurd rfl (h v)
  | violation => simp [Outcome.DepthLE]

theorem completes_of_reads_pos : ∀ (rs : List ARep) (fs : List Bool), 0 < findReads rs fs →
    findCompletes rs fs = true
  | r :: rs, f :: fs, h => by
    by_contra hn
    simp [findReads, hn] at h
  | [], _, _ => by simp [findCompletes]
  | _ :: _, [], h => by simp [findReads] at h

theorem elementPlaces_take (op : Expr) (Φ : Frame) (ts : List Thunk) (e : Expr) (n : Nat) :
    elementPlaces op Φ (ts.take n) e = (elementPlaces op Φ ts e).take n := by
  rw [elementPlaces_eq, elementPlaces_eq, condPlaces_take]

/-- A run of `find` over the conditions of the list `v`, with the list read as `v`, is a run of the
abstract step: `AStep.step` when it ends with no value, `AStep.found` when it finds an element. -/
theorem find_run {M : Memo} {rs : List Place} {o : Outcome}
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hch : ¬ w.Changes ⟨Φ, l⟩) (hF : Finds w.ctx M (.find l cond) Φ cond 1 ts rs o)
    (hvalid : Valid w M rs) :
    ∃ M' o', AStep w M' ⟨Φ, .find l cond⟩ (⟨Φ, l⟩ :: rs) o' ∧ Valid w M' (⟨Φ, l⟩ :: rs) := by
  obtain ⟨o', hF'⟩ := finds_congr (M' := setM M ⟨Φ, l⟩ (.val v)) hF
    (fun x hx => setM_ne _ (fun h => not_mem_condPlaces l (h ▸ hx))) (fun x hx => by
      by_cases hx' : x = ⟨Φ, l⟩
      · exact ⟨_, by rw [hx']; exact setM_at _ _ _⟩
      · obtain ⟨y, hy⟩ := finds_defd hF x hx
        exact ⟨y, by rw [setM_ne _ hx']; exact hy⟩)
  have hval := valid_set hvalid ((hpin _).mpr rfl)
  rcases finds_shape hF' with hn | ⟨j, t, rt, ht, hfs, htr, hft, hrs⟩
  · exact ⟨_, o', AStep.step (Step.find (setM_at _ _ _) hv hF')
      (not_element_of (by intro k h; cases h)) (notChanges_of rfl hch) (depth_noValue hn _), hval⟩
  · have hmem : ∀ j' t', j' ≤ j → ts[j']? = some t' →
        (⟨Φ.extend (.find l cond) t' (1 + j'), cond⟩ : Place) ∈ rs := by
      intro j' t' hj' ht'
      rw [hrs]
      apply List.mem_append_left
      apply List.mem_of_getElem? (i := j')
      rw [List.getElem?_take_of_lt (by omega), condPlaces_get, ht']
      rfl
    have hreads : (⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (j + 1)) cond) ++ rt =
        ⟨Φ, l⟩ :: rs := by
      rw [hrs, elementPlaces_eq, condPlaces_take]
      rfl
    refine ⟨_, o', ?_, hval⟩
    rw [← hreads]
    refine AStep.found ((hpin _).mpr rfl) hv ht (fun k' t' hk' ht' => ?_) ?_ hft hch
    · have := hval _ (List.mem_cons_of_mem _ (hmem k' t' (by omega) ht')) _ (hfs k' t' hk' ht')
      rwa [Nat.add_comm 1 k'] at this
    · have := hval _ (List.mem_cons_of_mem _ (hmem j t le_rfl ht)) _ htr
      rwa [Nat.add_comm 1 j] at this

/-- The runs of the abstract step at `find` over the one list `v`: a run of `Finds` (`AStep.step`)
or an element found (`AStep.found`). -/
theorem find_inv {M : Memo} {rs : List Place} {o : Outcome}
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hA : AStep w M ⟨Φ, .find l cond⟩ rs o) (hvalid : Valid w M rs) :
    (∃ rs' o', Finds w.ctx M (.find l cond) Φ cond 1 ts rs' o' ∧ rs = ⟨Φ, l⟩ :: rs') ∨
    ∃ j t rt o', ts[j]? = some t ∧
      (∀ j' t', j' < j → ts[j']? = some t' →
        MayOut w ⟨Φ.extend (.find l cond) t' (j' + 1), cond⟩ (.val (.bool false))) ∧
      MayOut w ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ (.val (.bool true)) ∧
      Forces M t rt o' ∧
      rs = ⟨Φ, l⟩ :: ((elementPlaces (.find l cond) Φ ts cond).take (j + 1) ++ rt) := by
  cases hA with
  | step hs _ _ _ =>
    cases hs with
    | find hl hv' hF =>
      have := (hpin _).mp (hvalid _ List.mem_cons_self _ hl)
      cases this
      rw [hv] at hv'
      cases hv'
      exact Or.inl ⟨_, _, hF, rfl⟩
    | findNone hl hn => exact absurd ((hpin _).mp (hvalid _ List.mem_cons_self _ hl)) (hn v)
  | found hl hv' ht hf hc h _ =>
    have := (hpin _).mp hl
    cases this
    rw [hv] at hv'
    cases hv'
    refine Or.inr ⟨_, _, _, _, ht, hf, hc, h, ?_⟩
    rw [elementPlaces_take]
    rfl
  | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-- **`foundAt`** over the conditions of a list decides the premises of `AStep.found` and
`ElemFrom.found` at the position `i`. -/
theorem foundAt_exact {ars : List ARec} {fs : List Bool}
    (hr : List.Forall₂ (ARec.Rep w) (elementPlaces (.find l cond) Φ ts cond) ars)
    (hf : List.Forall₂ (fun t f => f = true ↔ ∃ o, ForceOut w t o) ts fs) (i : Nat) :
    foundAt (ars.map (·.rep)) fs i = true ↔ ∃ t, ts[i]? = some t ∧
      (∀ i' t', i' < i → ts[i']? = some t' →
        MayOut w ⟨Φ.extend (.find l cond) t' (i' + 1), cond⟩ (.val (.bool false))) ∧
      MayOut w ⟨Φ.extend (.find l cond) t (i + 1), cond⟩ (.val (.bool true)) ∧
      ∃ o, ForceOut w t o := by
  rw [elementPlaces_eq] at hr
  rw [foundAt_iff (.find l cond) Φ cond ts 1 hr hf i]
  constructor
  · rintro ⟨t, ht, h1, h2, h3⟩
    refine ⟨t, ht, fun i' t' a b => ?_, by rwa [Nat.add_comm 1 i] at h2, h3⟩
    have := h1 i' t' a b
    rwa [Nat.add_comm 1 i'] at this
  · rintro ⟨t, ht, h1, h2, h3⟩
    refine ⟨t, ht, fun i' t' a b => ?_, by rwa [Nat.add_comm 1 i], h3⟩
    rw [Nat.add_comm 1 i']
    exact h1 i' t' a b

/-- **`find` over the one list `v` of a place that is not `Top`** (`hpin`): `findCompletes` decides
whether the abstract step has a run (`AStep.step` or `AStep.found`), and the places it may read
are the list, the conditions below `findReads`, and what forcing an element that may be found
reads (`foundAt`). -/
theorem find_exact {ars : List ARec} {fs : List Bool}
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hr : List.Forall₂ (ARec.Rep w) (elementPlaces (.find l cond) Φ ts cond) ars)
    (hf : List.Forall₂ (fun t f => f = true ↔ ∃ o, ForceOut w t o) ts fs) :
    (findCompletes (ars.map (·.rep)) fs = true ↔
      ∃ M rs o, AStep w M ⟨Φ, .find l cond⟩ rs o ∧ Valid w M rs) ∧
    ∀ ρ, ((∃ M rs o, AStep w M ⟨Φ, .find l cond⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      findCompletes (ars.map (·.rep)) fs = true ∧
        (ρ = ⟨Φ, l⟩ ∨
          (∃ i, i < findReads (ars.map (·.rep)) fs ∧
            (elementPlaces (.find l cond) Φ ts cond)[i]? = some ρ) ∨
          ∃ i t, foundAt (ars.map (·.rep)) fs i = true ∧ ts[i]? = some t ∧ ρ ∈ t.reads)) := by
  have hfa := foundAt_exact hr hf
  have hlen : (ars.map (·.rep)).length = fs.length := by
    rw [List.length_map, ← hr.length_eq, elementPlaces_eq, condPlaces_length, hf.length_eq]
  rw [elementPlaces_eq] at hr ⊢
  have hc := findCompletes_iff (w := w) w.ctx (.find l cond) Φ cond ts 1 hr hf
  have hR := findReads_iff (w := w) w.ctx (.find l cond) Φ cond ts 1 hr hf
  -- an element found reads the conditions up to it, below `findReads`
  have hfound : ∀ M rs o, AStep w M ⟨Φ, .find l cond⟩ rs o → Valid w M rs →
      ∀ j t rt o', ts[j]? = some t →
      (∀ j' t', j' < j → ts[j']? = some t' →
        MayOut w ⟨Φ.extend (.find l cond) t' (j' + 1), cond⟩ (.val (.bool false))) →
      MayOut w ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ (.val (.bool true)) →
      Forces M t rt o' → rs = ⟨Φ, l⟩ :: ((condPlaces (.find l cond) Φ cond 1 ts).take (j + 1) ++ rt) →
      foundAt (ars.map (·.rep)) fs j = true := by
    intro M rs o _ hvalid j t rt o' ht hfs htr hft hrs
    refine (hfa j).mpr ⟨t, ht, hfs, htr, _, forceOut_of_forces hft ?_⟩
    rw [hrs] at hvalid
    exact valid_sub hvalid fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  have part1 : findCompletes (ars.map (·.rep)) fs = true ↔
      ∃ M rs o, AStep w M ⟨Φ, .find l cond⟩ rs o ∧ Valid w M rs := by
    constructor
    · intro h
      obtain ⟨M, rs, o, hF, hvalid⟩ := hc.mp h
      obtain ⟨M', o', hA, hv'⟩ := find_run hpin hv hch hF hvalid
      exact ⟨M', _, o', hA, hv'⟩
    · rintro ⟨M, rs, o, hA, hvalid⟩
      rcases find_inv hpin hv hA hvalid with ⟨rs', o', hF, rfl⟩ | ⟨j, t, rt, o', ht, hfs, htr, hft, hrs⟩
      · exact hc.mpr ⟨M, rs', o', hF, valid_tail hvalid⟩
      · rw [elementPlaces_eq] at hrs
        have := hfound M rs o hA hvalid j t rt o' ht hfs htr hft hrs
        exact completes_of_reads_pos _ _ (by
          have := foundAt_lt _ _ j hlen this
          omega)
  refine ⟨part1, fun ρ => ⟨?_, ?_⟩⟩
  · rintro ⟨M, rs, o, hA, hvalid, hm⟩
    refine ⟨part1.mpr ⟨M, rs, o, hA, hvalid⟩, ?_⟩
    rcases find_inv hpin hv hA hvalid with ⟨rs', o', hF, rfl⟩ | ⟨j, t, rt, o', ht, hfs, htr, hft, hrs⟩
    · rcases List.mem_cons.mp hm with h | h
      · exact Or.inl h
      · exact Or.inr (hR ρ |>.mp ⟨M, rs', o', hF, valid_tail hvalid, h⟩)
    · rw [elementPlaces_eq] at hrs
      have hfj := hfound M rs o hA hvalid j t rt o' ht hfs htr hft hrs
      rw [hrs] at hm
      rcases List.mem_cons.mp hm with h | h
      · exact Or.inl h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
        have hij : i < j + 1 := by
          by_contra hn
          rw [List.getElem?_take] at hi
          simp [hn] at hi
        rw [List.getElem?_take_of_lt hij] at hi
        have := foundAt_lt _ _ j hlen hfj
        exact Or.inr (Or.inl ⟨i, by omega, hi⟩)
      · rw [forces_reads hft] at h
        exact Or.inr (Or.inr ⟨j, t, hfj, ht, h⟩)
  · rintro ⟨hC, h | h⟩
    · obtain ⟨M, rs, o, hF, hvalid⟩ := hc.mp hC
      obtain ⟨M', o', hA, hv'⟩ := find_run hpin hv hch hF hvalid
      exact ⟨M', _, o', hA, hv', h ▸ List.mem_cons_self⟩
    · obtain ⟨M, rs, o, hF, hvalid, hm⟩ := (hR ρ).mpr h
      obtain ⟨M', o', hA, hv'⟩ := find_run hpin hv hch hF hvalid
      exact ⟨M', _, o', hA, hv', List.mem_cons_of_mem _ hm⟩

end FindLift

/-! ## `lookup` over a concrete table -/

section Lookup

/-- `a` is at most `b` in the order of scalars. -/
def ScLe (a b : Sc) : Prop := a.cmp b = some .lt ∨ a.cmp b = some .eq

theorem sc_kind {x y z : Sc} {o o' : Ordering} (h1 : x.cmp y = some o) (h2 : y.cmp z = some o') :
    ∃ o'', x.cmp z = some o'' := by
  cases x <;> cases y <;> cases z <;> simp_all [Sc.cmp]

theorem sc_lt_of_le_lt {x y z : Sc} (h1 : ScLe x y) (h2 : y.cmp z = some .lt) :
    x.cmp z = some .lt := by
  obtain ⟨o, ho⟩ : ∃ o, x.cmp z = some o := by
    rcases h1 with h1 | h1 <;> exact sc_kind h1 h2
  cases o with
  | lt => exact ho
  | eq =>
    have hzx : ScLe z x := Or.inr (by simpa using Sc.cmp_swap ho)
    have := Sc.cmp_trans hzx h1
    have h3 := Sc.cmp_swap h2
    rw [h3] at this
    simp at this
  | gt =>
    have hzx : ScLe z x := Or.inl (by simpa using Sc.cmp_swap ho)
    have := Sc.cmp_trans hzx h1
    have h3 := Sc.cmp_swap h2
    rw [h3] at this
    simp at this

theorem sc_le_of_not_lt {a l x : Sc} (ha : ScLe a x) (hl : ScLe l x) (h : ¬ a.cmp l = some .lt) :
    ScLe l a := by
  obtain ⟨o0, h0⟩ : ∃ o, x.cmp l = some o := by
    rcases hl with hl | hl <;> exact ⟨_, Sc.cmp_swap hl⟩
  obtain ⟨o, ho⟩ : ∃ o, a.cmp l = some o := by
    rcases ha with ha | ha <;> exact sc_kind ha h0
  have hs := Sc.cmp_swap ho
  cases o with
  | lt => exact absurd ho h
  | eq => exact Or.inr (by simpa using hs)
  | gt => exact Or.inl (by simpa using hs)

theorem partMatchesB_iff (part : Value) (x : Sc) : partMatchesB part x = true ↔ partMatches part x := by
  cases part with
  | range lo hi =>
    simp only [partMatchesB, partMatches]
    cases h1 : scOf lo <;> cases h2 : scOf hi <;> simp
  | _ => simp [partMatchesB, partMatches]

theorem all_partMatchesB (P : List Value) (x : Sc) :
    P.all (partMatchesB · x) = true ↔ ∀ p ∈ P, partMatches p x := by
  simp [List.all_eq_true, partMatchesB_iff]

/-- The step of the greatest lower end in `freeCandidate`. -/
def candStep (acc : Option Sc) (v : Value) : Option Sc :=
  match v with
  | .range lo _ =>
    match acc, scOf lo with
    | none, some l => some l
    | some a, some l => if a.cmp l == some .lt then some l else some a
    | a, none => a
  | _ => acc

/-- A part that is not a range. -/
def nonRange (v : Value) : Bool :=
  match v with
  | .range _ _ => false
  | _ => true

theorem freeCandidate_eq (P : List Value) : freeCandidate P =
    match P.find? nonRange with
    | some v => scOf v
    | none => P.foldl candStep none := rfl

/-- The greatest lower end of ranges that all contain `x` is at most `x` and at least each lower
end. -/
theorem fold_max (x : Sc) : ∀ (P : List Value) (acc : Option Sc),
    (∀ p ∈ P, partMatches p x) → (∀ p ∈ P, ∃ lo hi, p = .range lo hi) →
    (∀ a, acc = some a → ScLe a x) → (acc.isSome ∨ P ≠ []) →
    ∃ c, P.foldl candStep acc = some c ∧ ScLe c x ∧ (∀ a, acc = some a → ScLe a c) ∧
      ∀ lo hi l, Value.range lo hi ∈ P → scOf lo = some l → ScLe l c
  | [], acc, _, _, hacc, hne => by
    rcases hne with hne | hne
    · obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp hne
      exact ⟨a, rfl, hacc a rfl, (fun a' h => by cases h; exact Or.inr (Sc.cmp_self _)),
        (fun _ _ _ h => by simp at h)⟩
    · exact absurd rfl hne
  | p :: P, acc, hm, hr, hacc, _ => by
    obtain ⟨lo, hi, rfl⟩ := hr p List.mem_cons_self
    obtain ⟨l, h, hl, hh, hlx, hxh⟩ := hm _ List.mem_cons_self
    have hlx' : ScLe l x := hlx
    -- the new accumulator
    obtain ⟨c0, hc0, hc0x, hac0, hlc0⟩ : ∃ c0, candStep acc (.range lo hi) = some c0 ∧ ScLe c0 x ∧
        (∀ a, acc = some a → ScLe a c0) ∧ ScLe l c0 := by
      cases acc with
      | none =>
        refine ⟨l, (by simp [candStep, hl]), hlx', (fun a h => by cases h), Or.inr (Sc.cmp_self l)⟩
      | some a =>
        have hax := hacc a rfl
        by_cases hlt : a.cmp l = some .lt
        · refine ⟨l, (by simp [candStep, hl, hlt]), hlx', (fun a' h => ?_), Or.inr (Sc.cmp_self l)⟩
          cases h
          exact Or.inl hlt
        · refine ⟨a, (by simp [candStep, hl, hlt]), hax, (fun a' h => ?_),
            sc_le_of_not_lt hax hlx' hlt⟩
          cases h
          exact Or.inr (Sc.cmp_self _)
    obtain ⟨c, hc, hcx, hcc0, hlc⟩ := fold_max x P (some c0)
      (fun q hq => hm q (List.mem_cons_of_mem _ hq)) (fun q hq => hr q (List.mem_cons_of_mem _ hq))
      (fun a h => by cases h; exact hc0x) (Or.inl rfl)
    have hc0c := hcc0 c0 rfl
    refine ⟨c, (by simpa [List.foldl_cons, hc0] using hc), hcx,
      (fun a ha => Sc.cmp_trans (hac0 a ha) hc0c), ?_⟩
    intro lo' hi' l' hm' hl'
    rcases List.mem_cons.mp hm' with he | hm'
    · simp only [Value.range.injEq] at he
      rw [he.1, hl] at hl'
      cases hl'
      exact Sc.cmp_trans hlc0 hc0c
    · exact hlc lo' hi' l' hm' hl'

theorem partMatches_nonrange {v : Value} (hv : ∀ lo hi, v ≠ .range lo hi) (x : Sc) :
    partMatches v x ↔ scOf v = some x := by
  cases v with
  | range lo hi => exact absurd rfl (hv lo hi)
  | _ => rfl

/-- **`freeCandidate`**: when some scalar matches every part of a non-empty list, the one candidate
does (ranges are half-open, so the greatest lower end matches if any scalar does). -/
theorem candidate_some {P : List Value} (hP : P ≠ []) {x : Sc} (hx : ∀ p ∈ P, partMatches p x) :
    ∃ c, freeCandidate P = some c ∧ ∀ p ∈ P, partMatches p c := by
  cases hf : P.find? nonRange with
  | some v =>
    have hvP := List.mem_of_find?_eq_some hf
    have hvr := List.find?_some hf
    have hnr : ∀ lo hi, v ≠ .range lo hi := by
      intro lo hi he
      rw [he] at hvr
      simp [nonRange] at hvr
    refine ⟨x, ?_, hx⟩
    rw [freeCandidate_eq, hf]
    exact (partMatches_nonrange hnr x).mp (hx v hvP)
  | none =>
    have hr : ∀ p ∈ P, ∃ lo hi, p = .range lo hi := by
      intro p hp
      have := List.find?_eq_none.mp hf p hp
      cases p with
      | range lo hi => exact ⟨lo, hi, rfl⟩
      | _ => simp [nonRange] at this
    obtain ⟨c, hc, hcx, -, hlc⟩ := fold_max x P none hx hr (fun a h => by cases h) (Or.inr hP)
    refine ⟨c, (by rw [freeCandidate_eq, hf]; exact hc), fun p hp => ?_⟩
    obtain ⟨lo, hi, rfl⟩ := hr p hp
    obtain ⟨l, h, hl, hh, -, hxh⟩ := hx _ hp
    exact ⟨l, h, hl, hh, hlc lo hi l hp hl, sc_lt_of_le_lt hcx hxh⟩

/-- **`placeMatches` at `Top`**: a key place that may be any scalar matches a non-empty list of
parts exactly when some scalar matches every part, decided by the one candidate. -/
theorem placeMatches_top (p : AParts) {P : List Value} (hP : P ≠ []) :
    placeMatches (.top p) P = true ↔ ∃ x, ∀ q ∈ P, partMatches q x := by
  have hPe : P.isEmpty = false := by simpa using hP
  constructor
  · intro h
    simp only [placeMatches, hPe, Bool.false_or] at h
    cases hc : freeCandidate P with
    | none => rw [hc] at h; cases h
    | some x =>
      rw [hc] at h
      exact ⟨x, (all_partMatchesB P x).mp h⟩
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, hcall⟩ := candidate_some hP hx
    simp only [placeMatches, hPe, Bool.false_or, hc]
    exact (all_partMatchesB P c).mpr hcall

/-- A value that is a scalar. -/
def scVal : Sc → Value
  | .bool b => .bool b
  | .num q => .num q
  | .ratio q => .amt q .ratio
  | .text s => .text s

theorem scOf_scVal (x : Sc) : scOf (scVal x) = some x := by
  cases x <;> rfl

theorem rigid_of_scOf {v : Value} {x : Sc} (h : scOf v = some x) : v.Rigid :=
  Value.Rigid.scalar (by intro hv; simp [scOf, hv] at h)

/-- **`placeMatches`** decides whether a key place with an exact rep may have a value whose scalar
matches every part of a non-empty list. -/
theorem placeMatches_iff {q : Place} {a : ARec} (h : ARec.Rep w q a) {P : List Value}
    (hP : P ≠ []) : placeMatches a.rep P = true ↔
      ∃ v x, MayOut w q (.val v) ∧ scOf v = some x ∧ ∀ p ∈ P, partMatches p x := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · obtain ⟨o, ho, hp⟩ := h.top.mp ⟨p, hr⟩
    rw [placeMatches_top p hP]
    constructor
    · rintro ⟨x, hx⟩
      have hrig : ∀ v, Outcome.val (scVal x) = Outcome.val v → v.Rigid := fun v hv => by
        cases hv
        exact rigid_of_scOf (scOf_scVal x)
      exact ⟨scVal x, x, MayOut.free ho hp hrig, scOf_scVal x, hx⟩
    · rintro ⟨v, x, -, -, hx⟩
      exact ⟨x, hx⟩
  · have hs := (h.single r hr).2
    simp only [placeMatches]
    constructor
    · intro hm
      cases hx : scOf r with
      | none => rw [hx] at hm; cases hm
      | some x =>
        rw [hx] at hm
        exact ⟨r, x, (hs _).mpr rfl, hx, (all_partMatchesB P x).mp hm⟩
    · rintro ⟨v, x, hv, hx, hP'⟩
      have := (hs _).mp hv
      cases this
      rw [hx]
      exact (all_partMatchesB P x).mpr hP'
  · simp only [placeMatches, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro v x hv hx _
    exact (h.plain f p hr).1 v (rigid_of_scOf hx) hv

/-- The parts of a key at the positions that read the key place `g`. -/
def partsAt (keys : List Nat) (parts : List Value) (g : Nat) : List Value :=
  (keys.zip parts).filterMap fun kp => if kp.1 == g then some kp.2 else none

theorem mem_partsAt {keys : List Nat} {parts : List Value} {g : Nat} {p : Value} :
    p ∈ partsAt keys parts g ↔ ∃ i : Nat, keys[i]? = some g ∧ parts[i]? = some p := by
  unfold partsAt
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨g', p'⟩, hm, he⟩
    by_cases hg : g' = g
    · subst hg
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at he
      subst he
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      exact ⟨i, (List.getElem?_zip_eq_some.mp hi).1, (List.getElem?_zip_eq_some.mp hi).2⟩
    · simp [hg] at he
  · rintro ⟨i, hk, hp⟩
    refine ⟨(g, p), List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hk, hp⟩), by simp⟩

/-- The scalars of the values of key places at the positions of a key, every part matching its
scalar, place by place. -/
theorem keys_match (sel : Nat → Value) : ∀ (keys : List Nat) (parts : List Value),
    (∃ xs, (keys.map sel).mapM scOf = some xs ∧ List.Forall₂ partMatches parts xs) ↔
      keys.length = parts.length ∧ ∀ (i g : Nat) (p : Value), keys[i]? = some g → parts[i]? = some p →
        ∃ x, scOf (sel g) = some x ∧ partMatches p x
  | [], [] => by simp
  | [], p :: parts => by simp
  | g :: keys, [] => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, List.length_cons,
      List.length_nil, Nat.add_one_ne_zero, false_and, iff_false, not_exists, not_and]
    intro xs h hf
    cases h1 : scOf (sel g) with
    | none => simp [h1] at h
    | some x =>
      cases h2 : (keys.map sel).mapM scOf with
      | none => simp [h1, h2] at h
      | some xs' =>
        simp [h1, h2] at h
        subst h
        cases hf
  | g :: keys, p :: parts => by
    have ih := keys_match sel keys parts
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, List.length_cons,
      Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨xs, hxs, hf⟩
      obtain ⟨x, hx, xs', hxs', rfl⟩ : ∃ x, scOf (sel g) = some x ∧ ∃ xs',
          (keys.map sel).mapM scOf = some xs' ∧ xs = x :: xs' := by
        cases hx : scOf (sel g) with
        | none => simp [hx] at hxs
        | some x =>
          cases hxs' : (keys.map sel).mapM scOf with
          | none => simp [hx, hxs'] at hxs
          | some xs' =>
            simp only [hx, hxs', Option.bind_some, Option.pure_def, Option.some.injEq] at hxs
            exact ⟨x, rfl, xs', rfl, hxs.symm⟩
      obtain ⟨hpx, hf'⟩ := List.forall₂_cons.mp hf
      obtain ⟨hl, hall⟩ := ih.mp ⟨xs', hxs', hf'⟩
      refine ⟨hl, fun i g' p' hk hp => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hp
        subst hk hp
        exact ⟨x, hx, hpx⟩
      | succ i => exact hall i g' p' (by simpa using hk) (by simpa using hp)
    · rintro ⟨hl, hall⟩
      obtain ⟨x, hx, hpx⟩ := hall 0 g p rfl rfl
      obtain ⟨xs', hxs', hf'⟩ := ih.mpr ⟨hl, fun i g' p' hk hp =>
        hall (i + 1) g' p' (by simpa using hk) (by simpa using hp)⟩
      exact ⟨x :: xs', by simp [hx, hxs'], List.Forall₂.cons hpx hf'⟩

theorem lookupRow_eq (places : List ARep) (keys : List Nat) (parts : List Value) :
    lookupRow places keys parts = (keys.length == parts.length &&
      places.zipIdx.all fun p => placeMatches p.1 (partsAt keys parts p.2)) := rfl

/-- **`lookupRow`** decides whether a row's key may be matched by one value per distinct key place
(`qs`, with exact reps), the place of each position of the key given by `keys`: a choice of a value
of each place whose scalars, read at the positions of the key, match the parts. -/
theorem lookupRow_iff {qs : List Place} {ars : List ARec} (hr : List.Forall₂ (ARec.Rep w) qs ars)
    {keys : List Nat} (hkl : ∀ g ∈ keys, g < qs.length) (hcov : ∀ g < qs.length, g ∈ keys)
    (parts : List Value) :
    lookupRow (ars.map (·.rep)) keys parts = true ↔
      ∃ sel : Nat → Value, (∀ g q, qs[g]? = some q → MayOut w q (.val (sel g))) ∧
        ∃ xs, (keys.map sel).mapM scOf = some xs ∧ List.Forall₂ partMatches parts xs := by
  have hlen : ars.length = qs.length := hr.length_eq.symm
  have hrep : ∀ (g : Nat) (q : Place) (a : ARec), qs[g]? = some q → ars[g]? = some a →
      ARec.Rep w q a := by
    intro g q a hq ha
    have := List.forall₂_iff_get.mp hr
    obtain ⟨hg, hq'⟩ := List.getElem?_eq_some_iff.mp hq
    obtain ⟨hg', ha'⟩ := List.getElem?_eq_some_iff.mp ha
    have := this.2 g hg hg'
    simp only [List.get_eq_getElem] at this
    rw [hq', ha'] at this
    exact this
  -- a key place read at some position has a non-empty list of parts
  have hne : ∀ g, g < qs.length → keys.length = parts.length → partsAt keys parts g ≠ [] := by
    intro g hg hl
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hcov g hg)
    obtain ⟨p, hp⟩ : ∃ p, parts[i]? = some p := by
      have : i < parts.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨_, List.getElem?_eq_getElem this⟩
    exact List.ne_nil_of_mem (mem_partsAt.mpr ⟨i, hi, hp⟩)
  rw [lookupRow_eq]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, hall⟩
    have hex : ∀ g, g < qs.length → ∃ v x, (∀ q, qs[g]? = some q → MayOut w q (.val v)) ∧
        scOf v = some x ∧ ∀ p ∈ partsAt keys parts g, partMatches p x := by
      intro g hg
      have hq : qs[g]? = some qs[g] := List.getElem?_eq_getElem hg
      have ha : ars[g]? = some ars[g] := List.getElem?_eq_getElem (by omega)
      have hm := hall (ars[g].rep, g) (List.mem_zipIdx_iff_getElem?.mpr (by simp [ha]))
      obtain ⟨v, x, hv, hx, hp⟩ := (placeMatches_iff (hrep g _ _ hq ha) (hne g hg hl)).mp hm
      exact ⟨v, x, fun q hq2 => by rw [hq] at hq2; cases hq2; exact hv, hx, hp⟩
    have : Nonempty Value := ⟨.bool false⟩
    have : Nonempty Sc := ⟨.bool false⟩
    choose! sel xsel hsel using hex
    refine ⟨sel, fun g q hq => (hsel g (List.getElem?_eq_some_iff.mp hq).1).1 q hq,
      (keys_match sel keys parts).mpr ⟨hl, fun i g p hk hp => ?_⟩⟩
    have hg := hkl g (List.mem_of_getElem? hk)
    obtain ⟨-, hx, hpm⟩ := hsel g hg
    exact ⟨xsel g, hx, hpm p (mem_partsAt.mpr ⟨i, hk, hp⟩)⟩
  · rintro ⟨sel, hsel, hm⟩
    obtain ⟨hl, hall⟩ := (keys_match sel keys parts).mp hm
    refine ⟨hl, fun ⟨r, g⟩ hmem => ?_⟩
    have hrg := List.mem_zipIdx_iff_getElem?.mp hmem
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hrg
    obtain ⟨a, ha, rfl⟩ := hrg
    have hg : g < qs.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp ha).1
    have hq : qs[g]? = some qs[g] := List.getElem?_eq_getElem hg
    refine (placeMatches_iff (hrep g _ _ hq ha) (hne g hg hl)).mpr ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hcov g hg)
    obtain ⟨p0, hp0⟩ : ∃ p, parts[i]? = some p := by
      have : i < parts.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨_, List.getElem?_eq_getElem this⟩
    obtain ⟨x, hx, -⟩ := hall i g p0 hi hp0
    refine ⟨sel g, x, hsel g _ hq, hx, fun p hp => ?_⟩
    obtain ⟨i', hk', hp'⟩ := mem_partsAt.mp hp
    obtain ⟨x', hx', hpx'⟩ := hall i' g p hk' hp'
    rw [hx] at hx'
    cases hx'
    exact hpx'

end Lookup

/-! ## `lookup` against the world -/

section LookupExact

theorem gets_iff {M : Memo} : ∀ {ps : List Place} {os : List Outcome},
    Gets M ps os ↔ List.Forall₂ (fun p o => M p = some o) ps os
  | [], [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | [], _ :: _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ :: _, [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | p :: ps, o :: os => by
    rw [List.forall₂_cons, ← gets_iff]
    constructor
    · intro h
      cases h with
      | cons h hr => exact ⟨h, hr⟩
    · rintro ⟨h, hr⟩
      exact .cons h hr

theorem mapM_value : ∀ {os : List Outcome} {vs : List Value},
    os.mapM Outcome.value? = some vs ↔ os = vs.map .val
  | [], vs => by cases vs <;> simp
  | o :: os, vs => by
    have ih := @mapM_value os
    cases o with
    | val v =>
      cases vs with
      | nil =>
        simp only [List.mapM_cons, Outcome.value?, List.map_nil, reduceCtorEq, iff_false]
        cases h : os.mapM Outcome.value? <;> simp
      | cons v' vs =>
        simp only [List.mapM_cons, Outcome.value?, List.map_cons, List.cons.injEq,
          Outcome.val.injEq]
        rw [← ih]
        cases h : os.mapM Outcome.value? <;> simp
    | violation S hS =>
      simp only [List.mapM_cons, Outcome.value?]
      cases vs <;> simp

theorem mapM_scOf : ∀ {vs : List Value} {xs : List Sc}, vs.mapM scOf = some xs →
    ∀ v ∈ vs, ∃ x, scOf v = some x
  | [], _, _, _, hv => by cases hv
  | v :: vs, xs, h, u, hu => by
    cases hx : scOf v with
    | none => simp [List.mapM_cons, hx] at h
    | some x =>
      cases hxs : vs.mapM scOf with
      | none => simp [List.mapM_cons, hx, hxs] at h
      | some xs' =>
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨x, hx⟩
        · exact mapM_scOf hxs u hu

theorem f2_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {u : List β},
    List.Forall₂ R l u → ∀ b ∈ u, ∃ a, R a b
  | _, _, .nil, _, hb => by cases hb
  | _, _, .cons h hr, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, h⟩
    · exact f2_right hr b hb

theorem f2_left {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {u : List β},
    List.Forall₂ R l u → ∀ a ∈ l, ∃ b, R a b
  | _, _, .nil, _, ha => by cases ha
  | _, _, .cons h hr, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, h⟩
    · exact f2_left hr a ha

theorem map_of_f2 {f : Nat → Value} : ∀ {gs : List Nat} {vs : List Value},
    List.Forall₂ (fun g v => f g = v) gs vs → gs.map f = vs
  | _, _, .nil => rfl
  | _, _, .cons h hr => by rw [List.map_cons, h, map_of_f2 hr]

/-- The value a memo gives the place of index `g`, when it is a value. -/
noncomputable def selOf (M : Memo) (qs : List Place) (g : Nat) : Value :=
  match qs[g]? with
  | some q =>
    match M q with
    | some (.val v) => v
    | _ => .bool false
  | none => .bool false

theorem sel_f2 {M : Memo} {qs : List Place} {Φ : Frame} : ∀ {ks : List Expr} {keys : List Nat}
    {vks : List Value},
    List.Forall₂ (fun e g => qs[g]? = some (⟨Φ, e⟩ : Place)) ks keys →
    List.Forall₂ (fun e v => M ⟨Φ, e⟩ = some (.val v)) ks vks →
    List.Forall₂ (fun g v => selOf M qs g = v) keys vks
  | [], _, _, .nil, .nil => .nil
  | _ :: _, _, _, .cons h1 r1, .cons h2 r2 => .cons (by simp [selOf, h1, h2]) (sel_f2 r1 r2)

theorem key_mem {M : Memo} {qs : List Place} {Φ : Frame} : ∀ {ks : List Expr} {keys : List Nat}
    {vks : List Value},
    List.Forall₂ (fun e g => qs[g]? = some (⟨Φ, e⟩ : Place)) ks keys →
    List.Forall₂ (fun e v => M ⟨Φ, e⟩ = some (.val v)) ks vks →
    ∀ g ∈ keys, ∃ e v, e ∈ ks ∧ qs[g]? = some ⟨Φ, e⟩ ∧ M ⟨Φ, e⟩ = some (.val v)
  | [], _, _, .nil, .nil, _, hg => by cases hg
  | _ :: _, _, _, .cons h1 r1, .cons h2 r2, g, hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_, _, List.mem_cons_self, h1, h2⟩
    · obtain ⟨e, v, he, hq, hM⟩ := key_mem r1 r2 g hg
      exact ⟨e, v, List.mem_cons_of_mem _ he, hq, hM⟩

/-- The memo of a lookup: the table, and the chosen value of each distinct key place. -/
noncomputable def lookM (tp : Place) (vt : Value) (qs : List Place) (sel : Nat → Value) : Memo :=
  fun r => if r = tp then some (.val vt) else
    if h : ∃ g, qs[g]? = some r then some (.val (sel h.choose)) else none

theorem lookM_q {tp : Place} {vt : Value} {qs : List Place} {sel : Nat → Value} (hnd : qs.Nodup)
    {g : Nat} {r : Place} (hg : qs[g]? = some r) (hr : r ≠ tp) :
    lookM tp vt qs sel r = some (.val (sel g)) := by
  have h : ∃ g, qs[g]? = some r := ⟨g, hg⟩
  unfold lookM
  rw [ite_eq_right_of_eq_false _ _ (eq_false hr), dite_eq_left_of_eq_true (eq_true h)]
  have hlt : g < qs.length := (List.getElem?_eq_some_iff.mp hg).1
  have he : g = h.choose := (hnd.getElem?_inj hlt).mp (by rw [hg, h.choose_spec])
  rw [← he]

theorem lookM_t (tp : Place) (vt : Value) (qs : List Place) (sel : Nat → Value) :
    lookM tp vt qs sel tp = some (.val vt) := by
  simp [lookM]

/-- A row of distinct rows whose key matches the scalars is the one `lookup` chooses. -/
theorem row_unique {rows : List (Instance × List Value)} (hD : Distinct rows) {xs : List Sc}
    {i : Instance} {key : List Value} (hm : (i, key) ∈ rows) (hk : List.Forall₂ partMatches key xs)
    (h : ∃ r, ∃ key, (r, key) ∈ rows ∧ List.Forall₂ partMatches key xs) : h.choose = i := by
  obtain ⟨key', hm', hk'⟩ := h.choose_spec
  by_contra hne
  have hne' : (h.choose, key') ≠ (i, key) := fun he => hne (Prod.mk.inj he).1
  have : Std.Symm (fun r s : Instance × List Value => ¬ Conflict r.2 s.2) :=
    ⟨fun _ _ hab hc => hab (by
      obtain ⟨vs, h1, h2⟩ := hc
      exact ⟨vs, h2, h1⟩)⟩
  exact List.Pairwise.forall hD hm' hm hne' ⟨xs, hk', hk⟩

/-- A key place may not be the table, which is pinned to a table and so has no scalar. -/
theorem table_not_key {tp : Place} {rows : List (Instance × List Value)}
    (hpin : ∀ o, MayOut w tp o ↔ o = .val (.keyed rows)) {q : Place} {v : Value} {x : Sc}
    (hq : MayOut w q (.val v)) (hx : scOf v = some x) : q ≠ tp := by
  rintro rfl
  have := (hpin _).mp hq
  cases this
  simp [scOf, view] at hx

/-- **`lookup`** of a pinned table of distinct rows may be instance `i` exactly when a row of `i`
passes `lookupRow` over the distinct key places `qs` (with exact reps), and the instance is within
the depth limit. `keys` gives, for each key expression, the index of its place in `qs`. -/
theorem lookup_exact {Φ : Frame} {tb : Expr} {ks : List Expr} {rows : List (Instance × List Value)}
    {qs : List Place} {ars : List ARec} {keys : List Nat}
    (hpin : ∀ o, MayOut w ⟨Φ, tb⟩ o ↔ o = .val (.keyed rows)) (hD : Distinct rows)
    (hnd : qs.Nodup) (hr : List.Forall₂ (ARec.Rep w) qs ars)
    (hks : List.Forall₂ (fun e g => qs[g]? = some (⟨Φ, e⟩ : Place)) ks keys)
    (hcov : ∀ g < qs.length, g ∈ keys) (i : Instance) :
    (∃ M rs, AStep w M ⟨Φ, .lookup tb ks⟩ rs (.val (.inst i)) ∧ Valid w M rs) ↔
      (∃ key, (i, key) ∈ rows ∧ lookupRow (ars.map (·.rep)) keys key = true) ∧
        (Outcome.val (.inst i)).DepthLE w.depthLimit := by
  have hkl : ∀ g ∈ keys, g < qs.length := by
    intro g hg
    obtain ⟨e, he⟩ := f2_right hks g hg
    exact (List.getElem?_eq_some_iff.mp he).1
  constructor
  · rintro ⟨M, rs, hA, hV⟩
    obtain ⟨hst, hd⟩ : Step w.ctx M ⟨Φ, .lookup tb ks⟩ rs (.val (.inst i)) ∧
        (Outcome.val (.inst i)).DepthLE w.depthLimit := by
      cases hA with
      | step h _ _ hd => exact ⟨h, hd⟩
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    refine ⟨?_, hd⟩
    cases hst with
    | lookup hg ho =>
      obtain ⟨vs, hvs, hf⟩ := strict_val_of ho
      have hos := mapM_value.mp hvs
      subst hos
      have hg' := gets_iff.mp hg
      cases vs with
      | nil => cases hg'
      | cons vt vks =>
        rw [List.map_cons, List.forall₂_cons, List.forall₂_map_left_iff,
          List.forall₂_map_right_iff] at hg'
        obtain ⟨ht, hks'⟩ := hg'
        have hvt := (hpin _).mp (hV _ List.mem_cons_self _ ht)
        cases hvt
        simp only [lookupOut, Option.map_eq_some_iff] at hf
        obtain ⟨xs, hxs, hdi⟩ := hf
        split at hdi
        · rename_i hex
          simp only [Outcome.val.injEq, Value.inst.injEq] at hdi
          obtain ⟨key, hm, hk⟩ := hex.choose_spec
          refine ⟨key, hdi ▸ hm, ?_⟩
          have hsel : keys.map (selOf M qs) = vks := map_of_f2 (sel_f2 hks hks')
          refine (lookupRow_iff hr hkl hcov key).mpr ⟨selOf M qs, ?_, xs, hsel ▸ hxs, hk⟩
          intro g q hq
          have hg := hcov g (List.getElem?_eq_some_iff.mp hq).1
          obtain ⟨e, v, he, hqe, hM⟩ := key_mem hks hks' g hg
          rw [hq] at hqe
          cases hqe
          have hsv : selOf M qs g = v := by simp [selOf, hq, hM]
          rw [hsv]
          exact hV _ (List.mem_cons_of_mem _ (List.mem_map_of_mem he)) _ hM
        · simp [Ctx.raise] at hdi
  · rintro ⟨⟨key, hm, hrow⟩, hd⟩
    obtain ⟨sel, hsel, xs, hxs, hk⟩ := (lookupRow_iff hr hkl hcov key).mp hrow
    have hscal : ∀ (g : Nat) (q : Place), qs[g]? = some q → q ≠ (⟨Φ, tb⟩ : Place) := by
      intro g q hq
      have hg := hcov g (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨x, hx⟩ := mapM_scOf hxs (sel g) (List.mem_map_of_mem hg)
      exact table_not_key hpin (hsel g q hq) hx
    obtain ⟨M, hMd⟩ : ∃ M, M = lookM ⟨Φ, tb⟩ (.keyed rows) qs sel := ⟨_, rfl⟩
    have hMt : M ⟨Φ, tb⟩ = some (.val (.keyed rows)) := by rw [hMd]; exact lookM_t _ _ _ _
    have hMq : ∀ (g : Nat) (q : Place), qs[g]? = some q → M q = some (.val (sel g)) := by
      intro g q hq
      rw [hMd]
      exact lookM_q hnd hq (hscal g q hq)
    have hG : Gets M ((⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩)
        ((Value.keyed rows :: keys.map sel).map .val) := by
      refine gets_iff.mpr ?_
      rw [List.map_cons, List.forall₂_cons, List.forall₂_map_left_iff, List.map_map,
        List.forall₂_map_right_iff]
      exact ⟨hMt, hks.imp (fun e g hq => hMq g _ hq)⟩
    have hex : ∃ r, ∃ key, (r, key) ∈ rows ∧ List.Forall₂ partMatches key xs := ⟨i, key, hm, hk⟩
    have ho : strict ((Value.keyed rows :: keys.map sel).map .val) (lookupOut w.ctx Φ) =
        some (.val (.inst i)) := by
      unfold strict
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [Outcome.IsVal])), mapM_value.mpr rfl]
      simp only [Option.bind_some, lookupOut, hxs, Option.map_some]
      rw [dite_eq_left_of_eq_true (eq_true hex), row_unique hD hm hk hex]
    refine ⟨M, _, AStep.step (Step.lookup hG ho) (not_element_of (fun k h => by cases h))
      (fun l b h => by simp [Expr.bodyOp?] at h) hd, ?_⟩
    intro r hr o' hMr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [hMt] at hMr
      cases hMr
      exact (hpin _).mpr rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      obtain ⟨g, hg⟩ := f2_left hks e he
      rw [hMq g _ hg] at hMr
      cases hMr
      exact hsel g _ hg

end LookupExact

end Decide

end Lemma.Ir
