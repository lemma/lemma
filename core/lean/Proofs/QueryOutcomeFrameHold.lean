module
public import Proofs.Stability
public import Proofs.ListKeys
public import Proofs.SiteInv
public import Proofs.QueryRenameSit
public import Proofs.QueryRank

/-! Part OE of goal 5, run 14: **the frame-hold lemma** (`step_hold`, the 54 rules of `Step` once) and
its world form (`hold_mayOut`, `hold_elem`, `hold_mayRead`), for a check whose binder predicate sees
the whole binder: the frame outside it, its operator, its thunk and its position
(`Check.bind : Frame → Expr → Thunk → Nat → Prop`).

This is `FramesSitedProof` (`Proofs/FramesSited.lean`) and the world part of `Ren`
(`Proofs/QueryRenameSit.lean`) with that one change: there `Check.bind` sees only the instance of the
frame and the thunk, which cannot state where a binder comes from (`OutcomeChain.Prov`: the element of
the list place of its operator in the frame outside it). A frame is extended only where a list
operator binds an element of its list (`HoldF.extend`), so the check is asked there of the frame, the
operator, the element and its position, and kept everywhere else as `FramesSited` keeps it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FrameHold

open ListKeysProof

/-! ## A predicate on the instances and the binders of frames -/

/-- What a predicate on values checks: every instance in a value, and every binder of a frame
together with the instance of the frame. -/
structure Check where
  inst : Instance → Prop
  /-- The binder: the frame outside it, its operator, its thunk and its position. -/
  bind : Frame → Expr → Thunk → Nat → Prop

mutual

/-- A value satisfies `C` when every instance in it, through ranges, lists, keyed tables and the
frames of pending thunks, satisfies `C.inst`, and every binder of those frames satisfies `C.bind`
with the instance of its frame. -/
inductive HoldV (C : Check) : Value → Prop where
  | bool (b : Bool) : HoldV C (.bool b)
  | num (q : ℚ) : HoldV C (.num q)
  | amt (q : ℚ) (m : Meas) : HoldV C (.amt q m)
  | text (s : List Nat) : HoldV C (.text s)
  | range {lo hi : Value} : HoldV C lo → HoldV C hi → HoldV C (.range lo hi)
  | list {ts : List Thunk} : (∀ t ∈ ts, HoldT C t) → HoldV C (.list ts)
  | inst {i : Instance} : HoldI C i → HoldV C (.inst i)
  | keyed {rows : List (Instance × List Value)} : (∀ r ∈ rows, HoldI C r.1) →
      (∀ r ∈ rows, ∀ p ∈ r.2, HoldV C p) → HoldV C (.keyed rows)

inductive HoldT (C : Check) : Thunk → Prop where
  | ready {v : Value} : HoldV C v → HoldT C (.ready v)
  | pending {e : Expr} {Φ : Frame} : HoldF C Φ → HoldT C (.pending e Φ)

/-- An instance satisfies `C` when `C.inst` holds of it and its arguments satisfy `C`. -/
inductive HoldI (C : Check) : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)} :
      C.inst (.mk d p args) → (∀ a ∈ args, HoldT C a.2) → HoldI C (.mk d p args)

/-- A frame satisfies `C` when its instance and its binders satisfy `C`, and `C.bind` holds of
each binder with the frame outside it, its operator and its position. -/
inductive HoldF (C : Check) : Frame → Prop where
  | mk {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {o : Option Nat} :
      HoldI C i → (∀ b ∈ bs, HoldT C b.1.1) →
      (∀ (k : Nat) (b : (Thunk × Nat) × Expr), bs[k]? = some b →
        C.bind (outside i bs o k) b.2 b.1.1 b.1.2) →
      HoldF C (.mk i bs o)

end

variable {C : Check}

/-- An outcome satisfies `C`: a violation, or a value that satisfies `C`. -/
def HoldO (C : Check) : Outcome → Prop
  | .val v => HoldV C v
  | .violation .. => True

/-- A memo keeps `C`: a place in a frame that satisfies `C` has an outcome that satisfies `C`. -/
def SoundHold (C : Check) (M : Memo) : Prop :=
  ∀ π o, M π = some o → HoldF C π.frame → HoldO C o

theorem HoldF.instance' {Φ : Frame} (h : HoldF C Φ) : HoldI C Φ.instance := by
  cases h with | mk hi _ => exact hi

theorem HoldF.bound {Φ : Frame} (h : HoldF C Φ) : ∀ b ∈ Φ.bound, HoldT C b.1.1 := by
  cases h with | mk _ hb => exact hb

theorem HoldF.binds {Φ : Frame} (h : HoldF C Φ) :
    ∀ (k : Nat) (b : (Thunk × Nat) × Expr), Φ.bound[k]? = some b →
      C.bind (outside Φ.instance Φ.bound Φ.owner k) b.2 b.1.1 b.1.2 := by
  cases h with | mk _ _ hb => exact hb

theorem HoldF.of_parts {Φ : Frame} (hi : HoldI C Φ.instance) (hb : ∀ b ∈ Φ.bound, HoldT C b.1.1)
    (hc : ∀ (k : Nat) (b : (Thunk × Nat) × Expr), Φ.bound[k]? = some b →
      C.bind (outside Φ.instance Φ.bound Φ.owner k) b.2 b.1.1 b.1.2) : HoldF C Φ := by
  cases Φ with | mk i bs o => exact HoldF.mk hi hb hc

theorem HoldF.binder {Φ : Frame} {k : Nat} {t : Thunk} (h : HoldF C Φ) (hk : Φ.binders[k]? = some t) :
    HoldT C t := by
  have hm : t ∈ Φ.binders := List.mem_of_getElem? hk
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  exact h.bound b hb

/-- A frame extended by a binder that satisfies `C`, and `C.bind` of the frame, the operator, the
thunk and the position. -/
theorem HoldF.extend {op : Expr} {Φ : Frame} (h : HoldF C Φ) {t : Thunk} (ht : HoldT C t) {j : Nat}
    (hc : C.bind Φ op t j) : HoldF C (Φ.extend op t j) := by
  obtain ⟨i, bs, o⟩ := Φ
  refine HoldF.mk h.instance' ?_ ?_
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ht
    · exact h.bound b hb
  · intro k b hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact hc
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      exact h.binds k b hk

theorem HoldI.frame {i : Instance} (h : HoldI C i) (l : Nat) : HoldF C (i.frame l) :=
  HoldF.mk h (by simp) (by simp)

theorem HoldI.frameOf {i : Instance} (h : HoldI C i) (l : Option Nat) : HoldF C (i.frameOf l) :=
  HoldF.mk h (by simp) (by simp)

theorem HoldI.sizeFrame {i : Instance} (h : HoldI C i) : HoldF C i.sizeFrame :=
  HoldF.mk h (by simp) (by simp)

theorem HoldI.argument {i : Instance} {l : Nat} {t : Thunk} (h : HoldI C i)
    (ht : i.argument l = some t) : HoldT C t := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ht
  cases h with
  | mk _ hs => exact hs a (List.mem_of_find?_eq_some ha)

theorem HoldV.inst_inv {i : Instance} (h : HoldV C (.inst i)) : HoldI C i := by
  cases h with | inst hi => exact hi

theorem HoldV.list_inv {ts : List Thunk} (h : HoldV C (.list ts)) : ∀ t ∈ ts, HoldT C t := by
  cases h with | list ht => exact ht

theorem HoldV.asList_inv {v : Value} {ts : List Thunk} (h : HoldV C v) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, HoldT C t := by
  cases h with
  | list ht => simp only [Value.asList?, Option.some.injEq] at hv; subst hv; exact ht
  | keyed hi _ =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact HoldT.ready (HoldV.inst (hi r hr))
  | bool => simp [Value.asList?] at hv
  | num => simp [Value.asList?] at hv
  | amt => simp [Value.asList?] at hv
  | text => simp [Value.asList?] at hv
  | range => simp [Value.asList?] at hv
  | inst => simp [Value.asList?] at hv

theorem HoldV.range_inv {lo hi : Value} (h : HoldV C (.range lo hi)) : HoldV C lo ∧ HoldV C hi := by
  cases h with | range h1 h2 => exact ⟨h1, h2⟩

theorem HoldO.noValue {o : Outcome} (h : o.NoValue) : HoldO C o := by
  cases o with
  | val v => exact absurd rfl (h v)
  | violation _ _ => trivial

theorem HoldO.violation (S : List Source) (h : S ≠ []) : HoldO C (.violation S h) := trivial

theorem HoldO.raise (c : Ctx) (Φ : Frame) (r : Requirement) : HoldO C (c.raise Φ r) := trivial

theorem HoldO.of_violationOf {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    HoldO C o := by
  obtain ⟨S', h', rfl⟩ := violationOf_violation h
  trivial

theorem HoldV.of_flat : ∀ v : Value, v.Flat → HoldV C v
  | .bool b, _ => .bool b
  | .num q, _ => .num q
  | .amt q m, _ => .amt q m
  | .text s, _ => .text s
  | .range lo hi, h => .range (HoldV.of_flat lo h.1) (HoldV.of_flat hi h.2)
  | .list _, h => absurd h (by simp [Value.Flat])
  | .inst _, h => absurd h (by simp [Value.Flat])
  | .keyed _, h => absurd h (by simp [Value.Flat])

theorem places_sit {Φ : Frame} (hF : HoldF C Φ) (es : List Expr) :
    ∀ r ∈ es.map (fun e => (⟨Φ, e⟩ : Place)), HoldF C r.frame := by
  intro r hr
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
  exact hF

theorem places_sit_f {α : Type} {Φ : Frame} (hF : HoldF C Φ) (es : List α) (f : α → Expr) :
    ∀ r ∈ es.map (fun x => (⟨Φ, f x⟩ : Place)), HoldF C r.frame := by
  intro r hr
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
  exact hF
theorem forces_sit {M : Memo} (hM : SoundHold C M) {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) (ht : HoldT C t) : HoldO C o ∧ ∀ r ∈ rs, HoldF C r.frame := by
  cases h with
  | ready =>
    cases ht with
    | ready hv => exact ⟨hv, by simp⟩
  | pending hm =>
    cases ht with
    | pending hf =>
      refine ⟨hM _ _ hm hf, ?_⟩
      intro r hr
      rw [List.mem_singleton] at hr
      subst hr
      exact hf

theorem gets_sit {M : Memo} (hM : SoundHold C M) {ps : List Place} {os : List Outcome}
    (h : Gets M ps os) (hp : ∀ p ∈ ps, HoldF C p.frame) : ∀ o ∈ os, HoldO C o := by
  induction h with
  | nil => simp
  | @cons π ps o os hm hr ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hM _ _ hm (hp π (by simp))
    · exact ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) x hx

theorem getJunction_sit {M : Memo} (hM : SoundHold C M) {b : Bool} {ps rs : List Place}
    {os : List Outcome} (h : GetJunction M b ps rs os) (hp : ∀ p ∈ ps, HoldF C p.frame) :
    (∀ r ∈ rs, HoldF C r.frame) ∧ ∀ o ∈ os, HoldO C o := by
  induction h with
  | nil => simp
  | @hit π ps o hm hd =>
    refine ⟨?_, ?_⟩
    · intro r hr
      rw [List.mem_singleton] at hr
      subst hr
      exact hp _ (by simp)
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact hM _ _ hm (hp π (by simp))
  | @next π ps rs o os hm hd hr ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp'))
    refine ⟨?_, ?_⟩
    · intro r hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hp _ (by simp)
      · exact ih1 r hr'
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hM _ _ hm (hp π (by simp))
      · exact ih2 x hx

theorem chooses_sit {M : Memo} (hM : SoundHold C M) {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) (hF : HoldF C Φ) :
    HoldO C o ∧ ∀ r ∈ rs, HoldF C r.frame := by
  induction h with
  | default hm => exact ⟨hM _ _ hm hF, by simpa using hF⟩
  | isTrue hc hb =>
    refine ⟨hM _ _ hb hF, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · rw [List.mem_singleton] at hr
      subst hr
      exact hF
  | isFalse hc hr ih =>
    refine ⟨ih.1, ?_⟩
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hF
    · exact ih.2 r hr'
  | other hc hn => exact ⟨HoldO.noValue hn, by simpa using hF⟩

theorem finds_hold {c : Ctx} {M : Memo} (hM : SoundHold C M) {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o)
    (hF : HoldF C Φ) : (∀ t ∈ ts, HoldT C t) →
    (∀ (i : Nat) (t : Thunk), ts[i]? = some t → C.bind Φ op t (k + i)) →
    HoldO C o ∧ ∀ r ∈ rs, HoldF C r.frame := by
  induction h with
  | nil => exact fun _ _ => ⟨HoldO.raise _ _ _, by simp⟩
  | isTrue hc h =>
    rename_i k t rest rt o
    intro hts hcs
    obtain ⟨h1, h2⟩ := forces_sit hM h (hts t (by simp))
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF.extend (hts t (by simp)) (by simpa using hcs 0 t (by simp))
    · exact h2 r hr
  | isFalse hc hr ih =>
    rename_i k t rest rs o
    intro hts hcs
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
      (fun i t' ht' => by
        have := hcs (i + 1) t' (by simpa using ht')
        rwa [show k + (i + 1) = k + 1 + i by omega] at this)
    refine ⟨ih1, ?_⟩
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hF.extend (hts t (by simp)) (by simpa using hcs 0 t (by simp))
    · exact ih2 r hr'
  | other hc hn =>
    rename_i k t rest o
    intro hts hcs
    refine ⟨HoldO.noValue hn, ?_⟩
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact hF.extend (hts t (by simp)) (by simpa using hcs 0 t (by simp))

theorem elementPlaces_hold {op : Expr} {Φ : Frame} (hF : HoldF C Φ) {ts : List Thunk}
    (hts : ∀ t ∈ ts, HoldT C t)
    (hcs : ∀ (j : Nat) (t : Thunk), ts[j]? = some t → C.bind Φ op t (j + 1)) (e : Expr) :
    ∀ r ∈ elementPlaces op Φ ts e, HoldF C r.frame := by
  intro r hr
  unfold elementPlaces at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
  exact hF.extend (hts _ (List.getElem_mem hi)) (hcs i _ (List.getElem?_eq_getElem hi))
theorem instanceAt_sit {c : Ctx} {M : Memo} (hM : SoundHold C M)
    (hroot : C.inst (.mk c.prog.root [] [])) {q : Key} {i : Instance}
    {rs : List Place} (h : InstanceAt c M q i rs) : HoldI C i ∧ ∀ r ∈ rs, HoldF C r.frame := by
  induction h with
  | root hq => exact ⟨HoldI.mk hroot (by simp), by simp⟩
  | app hi he h hp hq ih =>
    obtain ⟨ihi, ihr⟩ := ih
    refine ⟨(hM _ _ h (ihi.frameOf _)).inst_inv, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ihr r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact ihi.frameOf _
  | row hi hD hmm hm ht h hp hq ih =>
    obtain ⟨ihi, ihr⟩ := ih
    have hts := (hM _ _ hm (ihi.frame _)).list_inv
    obtain ⟨h1, h2⟩ := forces_sit hM h (hts _ (List.mem_of_getElem? ht))
    refine ⟨h1.inst_inv, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ihr r hr
      · rw [List.mem_singleton] at hr
        subst hr
        exact ihi.frame _
    · exact h2 r hr

theorem instancesAt_sit {c : Ctx} {M : Memo} (hM : SoundHold C M)
    (hroot : C.inst (.mk c.prog.root [] [])) {ks : List Key}
    {js : List Instance} {rs : List Place} (h : InstancesAt c M ks js rs) :
    (∀ j ∈ js, HoldI C j) ∧ ∀ r ∈ rs, HoldF C r.frame := by
  induction h with
  | nil => simp
  | cons h hr ih =>
    obtain ⟨h1, h2⟩ := instanceAt_sit hM hroot h
    refine ⟨?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h1
      · exact ih.1 j hj
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact h2 r hr'
      · exact ih.2 r hr'

theorem pathRead_sit {c : Ctx} {M : Memo} (hM : SoundHold C M)
    (hroot : C.inst (.mk c.prog.root [] [])) {q : Key} {o : Outcome}
    {rs : List Place} (h : PathRead c M q o rs) : ∀ r ∈ rs, HoldF C r.frame := by
  cases h with
  | inst hi _ => exact (instanceAt_sit hM hroot hi).2
  | missing hi _ _ _ _ _ _ _ _ =>
    obtain ⟨ihi, ihr⟩ := instanceAt_sit hM hroot hi
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ihr r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact ihi.frame _

theorem pathsRead_sit {c : Ctx} {M : Memo} (hM : SoundHold C M)
    (hroot : C.inst (.mk c.prog.root [] [])) {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsRead c M ks os rs) : ∀ r ∈ rs, HoldF C r.frame := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact pathRead_sit hM hroot hp r hr
    · exact ih r hr

theorem pathsReadW_sit {c : Ctx} {M : Memo} (hM : SoundHold C M)
    (hroot : C.inst (.mk c.prog.root [] [])) {w : Outcome} {ks : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsReadW c M w ks os rs) (hw : HoldO C w) :
    (∀ r ∈ rs, HoldF C r.frame) ∧ ∀ o ∈ os, HoldO C o := by
  induction h with
  | nil => simp
  | read hok hp _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact pathRead_sit hM hroot hp r hr
      · exact ih1 r hr
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · cases hp with
        | inst hi _ => exact HoldV.inst (instanceAt_sit hM hroot hi).1
        | missing => exact HoldO.raise _ _ _
      · exact ih2 o ho
  | wrong hw' _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨ih1, ?_⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hw
    · exact ih2 o ho

theorem sizePlaces_sit {names : List (Nat × Nat)} {os : List Outcome}
    (hos : ∀ x ∈ os, HoldO C x) : ∀ p ∈ sizePlaces names os, HoldF C p.frame := by
  intro p hp
  obtain ⟨m, u, j, hj, rfl⟩ := sizePlaces_mem hp
  exact (hos _ hj).inst_inv.sizeFrame

theorem sizeOut_sit {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome}
    (h : sizeOut c Φ m u oe = some o) (hoe : HoldO C oe) : HoldO C o := by
  cases oe with
  | violation S hS => simp only [sizeOut, Option.some.injEq] at h; subst h; exact hoe
  | val v =>
    simp only [sizeOut] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact HoldO.raise _ _ _
      · simp only [Option.some.injEq] at h; subst h; exact hoe
    · simp at h

/-! ## What the functions of the rules give -/

theorem strict_sit {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) (hos : ∀ x ∈ os, HoldO C x)
    (hf : ∀ vs, (∀ v ∈ vs, HoldV C v) → f vs = some o → HoldO C o) : HoldO C o := by
  rcases strict_cases h with ⟨S, h', rfl⟩ | ⟨vs, hm, hfv⟩
  · trivial
  · exact hf vs (fun v hv => hos _ ((mapM_value hm).2 v hv)) hfv

theorem needed_sit {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o) :
    HoldO C o := HoldO.of_violationOf h

theorem junction_sit {b : Bool} {os : List Outcome} {o : Outcome}
    (h : junction b os = some o) : HoldO C o := by
  unfold junction at h
  split_ifs at h with h1 h2
  · cases h; exact HoldV.bool _
  · cases h; exact HoldV.bool _
  · exact HoldO.of_violationOf h

theorem primOut_sit {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {o : Outcome}
    (h : primOut c Φ op vs = some o) : HoldO C o := by
  unfold primOut at h
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v =>
    subst hro
    exact HoldV.of_flat v (primitiveFlat_flat _ _ _ _ hr)
  | error cause =>
    subst hro
    exact HoldO.raise _ _ _

theorem rangeOut_sit {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, HoldV C v)
    (h : rangeOut vs = some o) : HoldO C o := by
  match vs, h with
  | [a, b], h =>
    simp only [rangeOut, Option.some.injEq] at h
    subst h
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    show HoldV C _
    unfold orderedRange
    split
    · exact HoldV.range hb ha
    · exact HoldV.range ha hb

theorem endOut_sit {u : Bool} {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, HoldV C v)
    (h : endOut u vs = some o) : HoldO C o := by
  match vs, h with
  | [.range lo hi], h =>
    simp only [endOut, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := (hs (.range lo hi) (by simp)).range_inv
    show HoldV C _
    cases u
    · exact h1
    · exact h2

theorem memberOut_sit {vs : List Value} {o : Outcome} (h : memberOut vs = some o) : HoldO C o := by
  unfold memberOut at h
  split at h
  · split at h
    · cases h; exact HoldV.bool _
    · simp at h
  · simp at h

theorem appendOut_sit {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, HoldV C v)
    (h : appendOut vs = some o) : HoldO C o := by
  match vs, h with
  | [a, b], h =>
    simp only [appendOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have ha := (hs a (by simp)).asList_inv hx
    have hb := (hs b (by simp)).asList_inv hy
    refine HoldV.list ?_
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ha t ht
    · exact hb t ht

theorem topOut_sit {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, HoldV C v) (h : topOut c Φ vs = some o) : HoldO C o := by
  match vs, h with
  | [l, .num q], h =>
    simp only [topOut, Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, h⟩ := h
    split_ifs at h
    · cases h
      have := (hs l (by simp)).asList_inv hts
      exact HoldV.list (fun t ht => this t (List.mem_of_mem_take ht))
    · cases h
      exact HoldO.raise _ _ _

theorem foldOut_sit {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} :
    ∀ {acc : Value} {o : Outcome}, HoldV C acc → foldOut c Φ op acc vs = some o → HoldO C o := by
  induction vs with
  | nil => intro acc o hacc h; simp only [foldOut, Option.some.injEq] at h; subst h; exact hacc
  | cons v vs ih =>
    intro acc o hacc h
    unfold foldOut at h
    cases hap : op.apply c.δ [acc, v] with
    | none => rw [hap] at h; simp at h
    | some r =>
      rw [hap] at h
      cases r with
      | ok r' => exact ih (HoldV.of_flat r' (primitiveFlat_flat _ _ _ _ hap)) h
      | error cause => simp only [Option.some.injEq] at h; subst h; exact HoldO.raise _ _ _

theorem sumOut_sit {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {o : Outcome}
    (h : sumOut c Φ ty vs = some o) : HoldO C o := by
  unfold sumOut at h
  obtain ⟨z, hz, hf⟩ := Option.bind_eq_some_iff.mp h
  refine foldOut_sit ?_ hf
  unfold zeroOf at hz
  split at hz
  all_goals first
    | (cases hz; first | exact HoldV.num _ | exact HoldV.amt _ _)
    | simp at hz

theorem productOut_sit {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, HoldV C v) (h : productOut c Φ vs = some o) : HoldO C o := by
  match vs, h with
  | [], h => simp only [productOut, Option.some.injEq] at h; subst h; exact HoldO.raise _ _ _
  | v :: vs, h => exact foldOut_sit (hs v (by simp)) h

theorem unitOut_sit {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : unitOut c Φ names exps dim vs = some o) : HoldO C o := by
  unfold unitOut at h
  obtain ⟨qs, hq, hro⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hro
    exact absurd hro (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hro
  cases hp : unitProduct 1 (qs.zip exps) with
  | error cause => rw [hp] at hro; cases hro; exact HoldO.raise _ _ _
  | ok p => rw [hp] at hro; cases hro; exact HoldV.amt _ _

theorem suppliedOut_sit {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : suppliedOut c Φ names n exps dim vs = some o) : HoldO C o := by
  unfold suppliedOut at h
  obtain ⟨qs, hq, hro⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hro
    exact absurd hro (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hro
  cases hp : suppliedProduct n (qs.zip exps) with
  | error cause => rw [hp] at hro; cases hro; exact HoldO.raise _ _ _
  | ok p => rw [hp] at hro; cases hro; exact HoldV.amt _ _

theorem ratioOut_sit {c : Ctx} {Φ : Frame} {n : ℚ} {u : RatioUnit} {o : Outcome}
    (ho : (primOut c Φ .mul [.num n, .num u.size]).map (fun r => match r with
      | .val (.num q) => .val (.amt q .ratio) | other => other) = some o) : HoldO C o := by
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp ho
  have h := primOut_sit (C := C) hr
  subst hro
  cases r with
  | val v => cases v <;> first | exact HoldV.amt _ _ | exact h
  | violation _ _ => exact h
theorem HoldV.keyed_inv {rows : List (Instance × List Value)} (h : HoldV C (.keyed rows)) :
    (∀ r ∈ rows, HoldI C r.1) ∧ ∀ r ∈ rows, ∀ p ∈ r.2, HoldV C p := by
  cases h with | keyed h1 h2 => exact ⟨h1, h2⟩

theorem parseRows_sit {P : Program} (fuel : Nat) :
    ∀ (vs : List Value) (rows : List (Instance × List Value)), (∀ v ∈ vs, HoldV C v) →
    P.parseRows fuel vs = some rows → ∀ r ∈ rows, HoldI C r.1 ∧ ∀ p ∈ r.2, HoldV C p := by
  induction fuel with
  | zero =>
    intro vs rows hs h r hr
    cases vs with
    | nil => simp [Program.parseRows] at h; subst h; simp at hr
    | cons v vs => simp [Program.parseRows] at h
  | succ fuel ih =>
    intro vs rows hs h r hr
    cases vs with
    | nil => simp [Program.parseRows] at h; subst h; simp at hr
    | cons v vs =>
      cases v with
      | inst j =>
        simp only [Program.parseRows] at h
        obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.mp h
        by_cases hlt : vs.length < n
        · simp [hlt] at h
        · simp only [hlt, ↓reduceIte] at h
          obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨(hs _ (by simp)).inst_inv, fun p hp =>
              hs p (List.mem_cons_of_mem _ (List.mem_of_mem_take hp))⟩
          · exact ih _ rest (fun v hv => hs v (List.mem_cons_of_mem _ (List.mem_of_mem_drop hv)))
              hrest r hr
      | _ => simp [Program.parseRows] at h

theorem keyedOut_sit {c : Ctx} {Φ : Frame} {idx : Bool} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, HoldV C v) (h : keyedOut c Φ idx vs = some o) : HoldO C o := by
  unfold keyedOut at h
  obtain ⟨rows, hp, hr⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows ≠ [] ∨ idx = true ∧ ¬ Distinct rows
  · simp only [h1, ↓reduceIte] at hr
    exact HoldO.of_violationOf hr
  · simp only [h1, ↓reduceIte] at hr
    by_cases h3 : Distinct rows
    · simp only [h3, ↓reduceIte] at hr
      cases idx with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        exact HoldV.bool _
      | true =>
        simp only [↓reduceIte, Option.some.injEq] at hr
        subst hr
        have hc := parseRows_sit _ vs rows hs hp
        exact HoldV.keyed (fun r hr => (hc r hr).1) (fun r hr => (hc r hr).2)
    · simp only [h3, ↓reduceIte, Option.some.injEq] at hr
      subst hr
      exact HoldV.bool _

theorem lookupOut_sit {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, HoldV C v) (h : lookupOut c Φ vs = some o) : HoldO C o := by
  match vs, h with
  | .keyed rows :: vs, h =>
    simp only [lookupOut] at h
    obtain ⟨ks', hks, hif⟩ := Option.map_eq_some_iff.mp h
    split at hif
    · rename_i hex
      subst hif
      obtain ⟨key, hmem, hfa⟩ := hex.choose_spec
      exact HoldV.inst ((hs _ (by simp)).keyed_inv.1 _ hmem)
    · subst hif
      exact HoldO.raise _ _ _

theorem keyPlaces_sit {P : Program} {j : Instance} {ps : List Place} (hj : HoldI C j)
    (h : keyPlaces P j = some ps) : ∀ p ∈ ps, HoldF C p.frame := by
  intro p hp
  unfold keyPlaces at h
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, hr⟩ := FRFoldKeyed.mapM_mem hm p hp
  obtain ⟨m, hm', rfl⟩ := Option.map_eq_some_iff.mp hr
  exact hj.frame l

theorem keys_sit {c : Ctx} {M : Memo} (hM : SoundHold C M) {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) :
    (∀ t ∈ ts, HoldT C t) → (∀ r ∈ rs, HoldF C r.frame) ∧ ∀ o ∈ os, HoldO C o := by
  induction h with
  | nil => simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro hts
    obtain ⟨h1, h2⟩ := forces_sit hM hf (hts t (by simp))
    have hj := h1.inst_inv
    have hpc := keyPlaces_sit hj hp
    have hoks := gets_sit hM hk hpc
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
    refine ⟨?_, ?_⟩
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · rcases List.mem_append.mp hr' with hr' | hr'
        · exact h2 r hr'
        · exact hpc r hr'
      · exact ih1 r hr'
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · rcases List.mem_append.mp hx with hx | hx
        · exact hoks x hx
        · exact ih2 x hx
  | @none t rest o rt rr os hf hn hr ih =>
    intro hts
    obtain ⟨h1, h2⟩ := forces_sit hM hf (hts t (by simp))
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
    refine ⟨?_, ?_⟩
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact h2 r hr'
      · exact ih1 r hr'
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact ih2 x hx

mutual

theorem readsSup_sit {c : Ctx} {M : Memo} (hM : SoundHold C M)
    (hroot : C.inst (.mk c.prog.root [] [])) {Φ : Frame} {i : Instance} {l : Nat}
    {T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (hrow : ∀ dd, (T = .list (.inst {dd}) ∨ T = .list (.row dd)) → ∀ n, rv = .rows n →
      ∀ j < n, C.inst (.mk dd (i.path ++ [.label l, .position (j + 1)]) []))
    (h : ReadsSup c M Φ i l Tm T rv rs o) :
    HoldO C o ∧ ∀ r ∈ rs, HoldF C r.frame := by
  cases h with
  | wrong _ => exact ⟨HoldO.raise _ _ _, by simp⟩
  | bool => exact ⟨HoldV.bool _, by simp⟩
  | num _ => exact ⟨HoldV.num _, by simp⟩
  | text _ => exact ⟨HoldV.text _, by simp⟩
  | amount hs hj hg ho =>
    obtain ⟨hrj, hoj⟩ := pathsReadW_sit hM hroot hj (HoldO.raise _ _ _)
    have hos := gets_sit hM hg (sizePlaces_sit hoj)
    refine ⟨strict_sit ho ?_ (fun vs _ hf => suppliedOut_sit hf), ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hoj x hx
      · exact hos x hx
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hrj r hr
    · exact sizePlaces_sit hoj r hr
  | ratio hs ho => exact ⟨ratioOut_sit ho, by simp⟩
  | range hs ha hb ho =>
    obtain ⟨ha1, ha2⟩ := readsSup_sit hM hroot (fun dd h => by rcases h with h | h <;> cases h) ha
    obtain ⟨hb1, hb2⟩ := readsSup_sit hM hroot (fun dd h => by rcases h with h | h <;> cases h) hb
    refine ⟨strict_sit ho ?_ (fun vs hvs hf => rangeOut_sit hvs hf), ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha1
      · rw [List.mem_singleton] at hx
        subst hx
        exact hb1
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact ha2 r hr
      · exact hb2 r hr
  | list hs hr ho =>
    obtain ⟨h1, h2⟩ := readsItems_sit hM hroot hr
    refine ⟨strict_sit ho h1 ?_, h2⟩
    intro vs hvs hf
    simp only [Option.some.injEq] at hf
    subst hf
    refine HoldV.list ?_
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact HoldT.ready (hvs v hv)
  | rowsInst hS =>
    subst hS
    refine ⟨HoldV.list ?_, by simp⟩
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact HoldT.ready (HoldV.inst (HoldI.mk (hrow _ (Or.inl rfl) _ rfl j (List.mem_range.mp hj))
      (by simp)))
  | rowsRow =>
    refine ⟨HoldV.list ?_, by simp⟩
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact HoldT.ready (HoldV.inst (HoldI.mk (hrow _ (Or.inr rfl) _ rfl j (List.mem_range.mp hj))
      (by simp)))

theorem readsItems_sit {c : Ctx} {M : Memo} (hM : SoundHold C M)
    (hroot : C.inst (.mk c.prog.root [] [])) {Φ : Frame} {i : Instance} {l : Nat}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) :
    (∀ o ∈ os, HoldO C o) ∧ ∀ r ∈ rs, HoldF C r.frame := by
  cases h with
  | nil => simp
  | cons hx hr =>
    obtain ⟨h1, h2⟩ := readsSup_sit hM hroot (fun dd h => by rcases h with h | h <;> cases h) hx
    obtain ⟨ih1, ih2⟩ := readsItems_sit hM hroot hr
    refine ⟨?_, ?_⟩
    · intro x hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact h1
      · exact ih1 x hx'
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact h2 r hr'
      · exact ih2 r hr'

end
theorem mapM_inst_sit {os : List Outcome} {js : List Instance} (hos : ∀ x ∈ os, HoldO C x)
    (hj : os.mapM Outcome.inst? = some js) : ∀ j ∈ js, HoldI C j := by
  intro j hj'
  obtain ⟨x, hx, hxj⟩ := FRFoldKeyed.mapM_mem hj j hj'
  cases x with
  | val v =>
    cases v <;> simp [Outcome.inst?] at hxj
    subst hxj
    exact (hos _ hx).inst_inv
  | violation _ _ => simp [Outcome.inst?] at hxj

theorem HoldI.holds {i : Instance} (h : HoldI C i) : C.inst i := by
  cases h with
  | mk hs _ => exact hs


/-- The rule of a place in a frame that satisfies `C`, read in a memo that keeps `C`, gives an
outcome that satisfies `C` and reads places in frames that satisfy `C`, when `C.inst` holds at the
root and at the instance that an application or a row of the place makes, and `C.bind` holds of the
elements of every list that the place reads in its own frame with the instance of the frame. -/
theorem step_hold {c : Ctx} {M : Memo} {π : Place} (hroot : C.inst (.mk c.prog.root [] []))
    (happ : ∀ f n args, π.expr = .apply f n args →
      C.inst (.mk f (π.frame.instance.path ++ [.application n] ++
        π.frame.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 π.frame))))
    (hrow : ∀ l fb D m dd n, π.expr = .given l fb →
      c.prog.definitions[π.frame.instance.definition]? = some D →
      D.member l = some m → (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) →
      π.frame.instance.argument l = none →
      c.req (π.frame.instance.path ++ [.label l]) = some (.rows n) →
      ∀ j < n, C.inst (.mk dd (π.frame.instance.path ++ [.label l, .position (j + 1)]) []))
    (hbind : ∀ l b v ts, π.expr.bodyOp? = some (l, b) → M ⟨π.frame, l⟩ = some (.val v) →
      v.asList? = some ts → ∀ (j : Nat) (t : Thunk), ts[j]? = some t →
        C.bind π.frame π.expr t (j + 1))
    (hM : SoundHold C M) {rs : List Place} {o : Outcome}
    (hF : HoldF C π.frame) (h : Step c M π rs o) :
    HoldO C o ∧ ∀ r ∈ rs, HoldF C r.frame := by
  obtain ⟨Φ, e⟩ := π
  change HoldF C Φ at hF
  cases h with
  | boolean => exact ⟨HoldV.bool _, by simp⟩
  | number => exact ⟨HoldV.num _, by simp⟩
  | text => exact ⟨HoldV.text _, by simp⟩
  | self => exact ⟨HoldV.inst hF.instance', by simp⟩
  | «name» hD hm h =>
    exact ⟨hM _ _ h (hF.instance'.frame _), by simpa using hF.instance'.frame _⟩
  | binder ht h => exact forces_sit hM h (hF.binder ht)
  | project he hD hm h =>
    have hj := (hM _ _ he hF).inst_inv
    refine ⟨hM _ _ h (hj.frame _), ?_⟩
    simp [hF, hj.frame _]
  | projectNone he hn => exact ⟨HoldO.noValue hn, by simpa using hF⟩
  | @apply _ f n args =>
    refine ⟨HoldV.inst (HoldI.mk (happ f n args rfl) ?_), by simp⟩
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact HoldT.pending hF
  | givenBound hb h => exact forces_sit hM h (hF.instance'.argument hb)
  | givenSupplied hb hD hm hr h =>
    exact readsSup_sit hM hroot
      (fun dd hT n hn j hj => hrow _ _ _ _ dd n rfl hD hm hT hb (hn ▸ hr) j hj) h
  | givenFallback hb hr h => exact ⟨hM _ _ h hF, by simpa using hF⟩
  | givenPresent hb hr => exact ⟨HoldO.raise _ _ _, by simp⟩
  | unit h hs ho =>
    have hos := gets_sit hM h (places_sit_f hF _ _)
    have hosS := gets_sit hM hs (sizePlaces_sit hos)
    refine ⟨strict_sit ho ?_ (fun vs _ hf => unitOut_sit hf), ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hos x hx
      · exact hosS x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact places_sit_f hF _ _ r hr
      · exact sizePlaces_sit hos r hr
  | sizeOf hΦ hD he hh ho => exact ⟨sizeOut_sit ho (hM _ _ hh hF), by simpa using hF⟩
  | prim h ho =>
    exact ⟨strict_sit ho (gets_sit hM h (places_sit hF _))
      (fun vs _ hf => primOut_sit hf), places_sit hF _⟩
  | range h ho =>
    exact ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => rangeOut_sit hvs hf), by simp [hF]⟩
  | lower h ho =>
    exact ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => endOut_sit hvs hf), by simp [hF]⟩
  | upper h ho =>
    exact ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => endOut_sit hvs hf), by simp [hF]⟩
  | member h ho =>
    exact ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => memberOut_sit hf), by simp [hF]⟩
  | and h ho =>
    exact ⟨junction_sit ho, (getJunction_sit hM h (places_sit hF _)).1⟩
  | or h ho =>
    exact ⟨junction_sit ho, (getJunction_sit hM h (places_sit hF _)).1⟩
  | choose h => exact chooses_sit hM h hF
  | violate h ho =>
    refine ⟨strict_sit ho (gets_sit hM h (places_sit hF _)) ?_, places_sit hF _⟩
    intro vs _ hf
    simp only [Option.some.injEq] at hf
    subst hf
    exact HoldO.raise _ _ _
  | list =>
    refine ⟨HoldV.list ?_, by simp⟩
    intro t ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
    exact HoldT.pending hF
  | append h ho =>
    exact ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => appendOut_sit hvs hf), by simp [hF]⟩
  | map hl hva =>
    have hts := (hM _ _ hl hF).asList_inv hva
    refine ⟨HoldV.list ?_, by simp [hF]⟩
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
    exact HoldT.pending (hF.extend (hts _ (List.getElem_mem hi))
      (hbind _ _ _ _ rfl hl hva i _ (List.getElem?_eq_getElem hi)))
  | mapNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | filter hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva)
    refine ⟨strict_sit ho (gets_sit hM h (hep _)) ?_, ?_⟩
    · intro vs _ hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact HoldV.list (fun t ht => hts t (keep_sub t ht))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact hep _ r hr
  | filterNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | sort hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva)
    refine ⟨strict_sit ho (gets_sit hM h (hep _)) ?_, ?_⟩
    · intro vs _ hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact HoldV.list (fun t ht => hts t (sortThunks_sub t ht))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact hep _ r hr
  | sortNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | find hl hva h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := finds_hold hM h hF hts (fun i t ht => by
      rw [Nat.add_comm]; exact hbind _ _ _ _ rfl hl hva i t ht)
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | findNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | any hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, -⟩ := getJunction_sit hM h (elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva) _)
    refine ⟨junction_sit ho, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | anyNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | all hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, -⟩ := getJunction_sit hM h (elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva) _)
    refine ⟨junction_sit ho, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | allNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | sum hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva)
    refine ⟨strict_sit ho (gets_sit hM h (hep _)) (fun vs _ hf => sumOut_sit hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hep _ r hr
  | sumNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | product hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva)
    refine ⟨strict_sit ho (gets_sit hM h (hep _))
      (fun vs hvs hf => productOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hep _ r hr
  | productNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | top h ho =>
    exact ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => topOut_sit hvs hf), by simp [hF]⟩
  | first hl hva h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := forces_sit hM h (hts _ (by simp))
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | firstEmpty hl _ => exact ⟨HoldO.raise _ _ _, by simp [hF]⟩
  | firstNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | last hl hva ht h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := forces_sit hM h (hts _ (List.mem_of_getLast? ht))
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | lastEmpty hl _ => exact ⟨HoldO.raise _ _ _, by simp [hF]⟩
  | lastNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | unique hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := keys_sit hM h hts
    refine ⟨strict_sit ho h2 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | uniqueNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | index hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := keys_sit hM h hts
    refine ⟨strict_sit ho h2 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | indexNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | lookup h ho =>
    exact ⟨strict_sit ho (gets_sit hM h (places_sit hF (_ :: _)))
      (fun vs hvs hf => lookupOut_sit hvs hf), places_sit hF (_ :: _)⟩


/-! ## The world keeps the check -/

open QueryDepthW.Rank QueryDepthW.Fix

variable {C : Check}

theorem rigid_at {v : Value} (h : v.Rigid) : HoldV C v := by
  induction h with
  | scalar hv =>
    rename_i v
    cases v with
    | bool b => exact .bool b
    | num q => exact .num q
    | amt q m => exact .amt q m
    | text s => exact .text s
    | _ => simp [view] at hv
  | range _ _ iha ihb => exact .range iha ihb

theorem rigid_out {o : Outcome} (hv : ∀ v, o = .val v → v.Rigid) : HoldO C o := by
  cases o with
  | val v => exact rigid_at (hv v rfl)
  | violation => trivial

theorem reads_at {t : Thunk} (ht : HoldT C t) : ∀ r ∈ t.reads, HoldF C r.frame := by
  cases ht with
  | ready => simp [Thunk.reads]
  | pending hf =>
    intro r hr
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    exact hf

theorem pending_frame {e : Expr} {Ψ : Frame} (ht : HoldT C (.pending e Ψ)) : HoldF C Ψ := by
  cases ht with
  | pending hf => exact hf

theorem bound_frame {Φ : Frame} {k : Nat} {t : Thunk} {j : Nat} {op : Expr} (hF : HoldF C Φ)
    (hk : Φ.bound[k]? = some ((t, j), op)) : HoldT C t :=
  hF.bound _ (List.mem_of_getElem? hk)

/-- A memo restricted to the places read. -/
noncomputable def restrict (M : Memo) (rs : List Place) : Memo :=
  fun r => if r ∈ rs then M r else none

theorem eqOn_restrict (M : Memo) (rs : List Place) : M.EqOn (restrict M rs) rs := by
  intro r hr
  simp [restrict, hr]

theorem eqOn_restrict_sub {M : Memo} {rs rt : List Place} (h : ∀ r ∈ rt, r ∈ rs) :
    M.EqOn (restrict M rs) rt := by
  intro r hr
  simp [restrict, h r hr]

theorem sound_restrict {M : Memo} {rs : List Place}
    (hM : ∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o') :
    SoundHold C (restrict M rs) := by
  intro r o h hF
  simp only [restrict] at h
  split at h
  · exact hM r (by assumption) hF o h
  · cases h

/-! ## The world keeps the sites -/

section World

variable {w : World} {A : Annotations} {L : Limits}

theorem getElem?_of_take {α : Type} {xs : List α} {n j : Nat} {x : α}
    (h : (xs.take n)[j]? = some x) : xs[j]? = some x := by
  rw [List.getElem?_take] at h
  split at h
  · exact h
  · cases h

theorem elem_good (hR : RankedWorld w A) {κ : Place} {t : Thunk} (hκ : GoodP w A κ)
    (ht : ElemFrom w κ t) : ∀ r ∈ t.reads, GoodP w A r := by
  intro r hr
  cases t with
  | ready => simp [Thunk.reads] at hr
  | pending e Ψ =>
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    exact (hR.elem hκ ht).1


/-- What a check `C` needs of the world for every outcome, element and read of a good place to keep
it: `C.inst` holds at the root, at the instance that an application at a good place in a frame that
satisfies `C` makes, at the rows that the request gives and at the row at the position `0` of an
unsettled `given`; `C.bind` holds of the elements of a list that a good place in such a frame may
have, and of a thunk pending in the frame at the position `0` over a list place that may have a
`present` source, with the instance of the frame. -/
structure WorldCheck (w : World) (A : Annotations) (C : Check) : Prop where
  root : C.inst (.mk w.ctx.prog.root [] [])
  app : ∀ {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}, GoodP w A ⟨Φ, .apply f n args⟩ →
    HoldF C Φ → MayOut w ⟨Φ, .apply f n args⟩ (.val (.inst (.mk f (Φ.instance.path ++
      [.application n] ++ Φ.positions.map Segment.position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ))))) →
    C.inst (.mk f (Φ.instance.path ++ [.application n] ++
      Φ.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 Φ)))
  row : ∀ {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl} {dd n : Nat},
    GoodP w A ⟨Φ, .given l fb⟩ → HoldF C Φ →
    w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) → Φ.instance.argument l = none →
    w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows n) →
    ∀ j < n, C.inst (.mk dd (Φ.instance.path ++ [.label l, .position (j + 1)]) [])
  sup : ∀ {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl} {dd : Nat}, HoldF C Φ →
    Φ.instance.argument l = none →
    w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) → w.Unsettled Φ l m.ty →
    Key.rows (Φ.keyOf l ++ [.position 0]) ≤ w.rowLimit →
    C.inst (.mk dd (Φ.keyOf l ++ [.position 0]) [])
  list : ∀ {π : Place} {v : Value} {ts : List Thunk} {j : Nat} {t : Thunk}, GoodP w A π →
    HoldF C π.frame → ¬ w.Changes π → MayOut w π (.val v) → v.asList? = some ts →
    ts[j]? = some t → ∀ (op b : Expr), op.bodyOp? = some (π.expr, b) →
      C.bind π.frame op t (j + 1)
  pend : ∀ {Φ : Frame} {op l b : Expr}, op.bodyOp? = some (l, b) → MayBePresent w ⟨Φ, l⟩ →
    HoldF C Φ → C.bind Φ op (.pending l Φ) 0

theorem supplied_hold {C : Check} (H : WorldCheck w A C) {Φ : Frame} {l : Nat} {D : Definition}
    {m : MemberDecl} {o : Outcome} (hF : HoldF C Φ) (hb : Φ.instance.argument l = none)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hs : w.Unsettled Φ l m.ty) (h : Supplied w.ctx w.rowLimit Φ l m.ty o) : HoldO C o := by
  cases h with
  | shape => exact HoldO.raise _ _ _
  | rows hT hN =>
    refine HoldV.list fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    exact HoldT.ready (HoldV.inst (HoldI.mk (H.sup hF hb hD hm hT hs hN) (by simp)))

section Hold

variable {C : Check}

mutual

theorem hold_aStep (H : WorldCheck w A C) (hR : RankedWorld w A) {M : Memo} {π : Place}
    {rs : List Place} {o : Outcome} (h : AStep w M π rs o) :
    GoodP w A π → HoldF C π.frame → (∀ r ∈ rs, GoodP w A r) →
    (∀ r ∈ rs, HoldF C r.frame → ¬ w.Changes r → ∀ v, M r = some (.val v) → ∀ ts,
      v.asList? = some ts → ∀ (j : Nat) (t : Thunk), ts[j]? = some t →
        ∀ (op b : Expr), op.bodyOp? = some (r.expr, b) → C.bind r.frame op t (j + 1)) →
    (∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o') →
    HoldO C o ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | @AStep.step _ M π rs o hs hel hch hd => fun hg hF _ hB hM =>
    step_hold H.root
      (fun f n args he => by
        obtain ⟨Φ, e⟩ := π
        simp only at he
        subst he
        cases hs
        exact H.app hg hF (MayOut.step (M := ‹Memo›) (AStep.step Step.apply hel hch hd) (by simp)))
      (fun l fb D m dd n he hD hm hT hb hr j hj => by
        obtain ⟨Φ, e⟩ := π
        simp only at he
        subst he
        exact H.row hg hF hD hm hT hb hr j hj)
      (fun l b v ts hbo hm hv j t ht => by
        simp only [restrict] at hm
        split at hm
        · rename_i hmem
          exact hB _ hmem hF (hch l b hbo) v hm ts hv j t ht π.expr b hbo
        · cases hm)
      (sound_restrict hM) hF (hs.congr (eqOn_restrict M rs))
  | .supplied hb hD hm hs ho => fun _ hF _ _ _ => ⟨supplied_hold H hF hb hD hm hs ho, by simp⟩
  | .openReads _ _ _ _ _ _ hu => fun _ _ hgr _ _ => ⟨HoldO.raise _ _ _, hold_unit H hR hu hgr⟩
  | .member hj _ _ hM' => fun _ hF hgr _ hM => by
    have hJ := HoldV.inst_inv (hold_mayOut H hR hj (hgr _ (by simp)) hF)
    refine ⟨hM _ (by simp) (hJ.frame _) _ hM', ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hF
    · exact hJ.frame _
  | @AStep.head _ M Φ l v t ts rt o hl hv hFo => fun _ hF hgr _ hM => by
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hgr _ (by simp)) hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (by simp))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @AStep.tail _ M Φ l v t ts rt o hl hv ht hFo => fun _ hF hgr _ hM => by
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hgr _ (by simp)) hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (List.mem_of_getLast? ht))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @AStep.found _ M Φ l cond v ts k t rt o hl hv ht _ _ hFo hchl => fun _ hF hgr _ hM => by
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hgr _ (by simp)) hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_append_right _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (List.mem_of_getElem? ht))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact elementPlaces_hold hF (fun t' ht' => hv' t' (List.mem_of_mem_take ht'))
          (fun j t' ht' => H.list (π := ⟨Φ, l⟩) (hgr _ (by simp)) hF hchl hl hv
            (getElem?_of_take ht') _ _ rfl) cond r hr
    · exact hf.2 r hr
  | .keys _ hl hv hK ho => fun _ hF hgr _ _ => by
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hgr _ (by simp)) hF) hv
    have hk := hold_keys H hR hK hv' (fun r hr => hgr r (List.mem_cons_of_mem _ hr))
    refine ⟨strict_sit ho hk.1 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hk.2 r hr
termination_by structural h

theorem hold_keys (H : WorldCheck w A C) (hR : RankedWorld w A) {ts : List Thunk}
    {rs : List Place} {os : List Outcome} (h : KeysW w ts rs os) :
    (∀ t ∈ ts, HoldT C t) → (∀ r ∈ rs, GoodP w A r) →
    (∀ o ∈ os, HoldO C o) ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | .nil => fun _ _ => ⟨by simp, by simp⟩
  | @KeysW.cons _ t rest j ps rr oks os hf hp hl hk hr => fun ht hgr => by
    have hT := ht t (by simp)
    have hJ := HoldV.inst_inv (hold_force H hR hf hT (fun r h => hgr r (by simp [h])))
    have hps := keyPlaces_sit hJ hp
    have hrest := hold_keys H hR hr (fun t' h => ht t' (by simp [h]))
      (fun r h => hgr r (by simp [h]))
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact HoldV.inst hJ
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨n, hn, hxn⟩ := List.getElem_of_mem hx
        have hn' : n < ps.length := by omega
        have hpn : ps[n]? = some ps[n] := List.getElem?_eq_getElem hn'
        have hxn' : oks[n]? = some x := by rw [List.getElem?_eq_getElem hn, hxn]
        exact hold_mayOut H hR (hk n _ x hpn hxn')
          (hgr _ (by simp [List.getElem_mem hn'])) (hps _ (List.getElem_mem hn'))
      · exact hrest.1 x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact reads_at hT r hr
        · exact hps r hr
      · exact hrest.2 r hr
  | @KeysW.none _ t rest o rr os hf hn hr => fun ht hgr => by
    have hT := ht t (by simp)
    have hrest := hold_keys H hR hr (fun t' h => ht t' (by simp [h]))
      (fun r h => hgr r (by simp [h]))
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact HoldO.noValue hn
      · exact hrest.1 x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact reads_at hT r hr
      · exact hrest.2 r hr
termination_by structural h

theorem hold_force (H : WorldCheck w A C) (hR : RankedWorld w A) {t : Thunk} {o : Outcome}
    (h : ForceOut w t o) : HoldT C t → (∀ r ∈ t.reads, GoodP w A r) → HoldO C o :=
  match h with
  | .ready => fun ht _ => by
    cases ht with
    | ready hv => exact hv
  | .pending hm => fun ht hg =>
    hold_mayOut H hR hm (hg _ (by simp [Thunk.reads])) (pending_frame ht)
termination_by structural h

theorem hold_aInst (H : WorldCheck w A C) (hR : RankedWorld w A) {p : Key} {i : Instance}
    {rs : List Place} (h : AInstanceAt w p i rs) :
    (∀ r ∈ rs, GoodP w A r) → HoldI C i ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | .root => fun _ => ⟨HoldI.mk H.root (by simp), by simp⟩
  | .app hi _ hm _ => fun hgr => by
    have ih := hold_aInst H hR hi (fun r h => hgr r (by simp [h]))
    have hJ := HoldV.inst_inv (hold_mayOut H hR hm (hgr _ (by simp)) (ih.1.frameOf _))
    refine ⟨hJ, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.frameOf _
  | .row hi _ _ _ ht hf _ => fun hgr => by
    have ih := hold_aInst H hR hi (fun r h => hgr r (by simp [h]))
    have hT := hold_elem H hR ht (hgr _ (by simp)) (ih.1.frame _)
    have hJ := HoldV.inst_inv (hold_force H hR hf hT (fun r h => hgr r (by simp [h])))
    refine ⟨hJ, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ih.2 r hr
      · simp only [List.mem_singleton] at hr
        subst hr
        exact ih.1.frame _
    · exact reads_at hT r hr
termination_by structural h

theorem hold_unit (H : WorldCheck w A C) (hR : RankedWorld w A) {f : Key × Nat × Nat × Int}
    {rs : List Place} (h : UnitReads w f rs) :
    (∀ r ∈ rs, GoodP w A r) → ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | .size _ hi => fun hgr => by
    have ih := hold_aInst H hR hi (fun r h => hgr r (by simp [h]))
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.sizeFrame
  | .list _ _ hi _ _ _ => fun hgr => by
    have ih := hold_aInst H hR hi (fun r h => hgr r (by simp [h]))
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.frame _
termination_by structural h

/-- **The outcomes of a good place in a frame that satisfies `C` satisfy `C`.** -/
theorem hold_mayOut (H : WorldCheck w A C) (hR : RankedWorld w A) {π : Place} {o : Outcome}
    (h : MayOut w π o) : GoodP w A π → HoldF C π.frame → HoldO C o :=
  match h with
  | .step hA hr => fun hg hF =>
    have hrs := hR.step hg hA hr
    (hold_aStep H hR hA hg hF (fun r h => (hrs r h).1)
      (fun r h hFr hnc _ hM _ hv j _ ht op b hbo =>
        H.list (j := j) (hrs r h).1 hFr hnc (hr r h _ hM) hv ht op b hbo)
      (fun r h hFr o' hM => hold_mayOut H hR (hr r h o' hM) (hrs r h).1 hFr)).1
  | .free _ _ hv => fun _ _ => rigid_out hv
  | .split _ _ _ hv => fun _ _ => rigid_out hv
  | .opened _ _ _ _ hv => fun _ _ => rigid_out hv
  | .unknown _ hv => fun _ _ => rigid_out hv
  | .element hk ht ho => fun hg hF =>
    have hl := hR.element hg hk
    have hT := hold_elem H hR ht hl.1 (pending_frame (bound_frame hF hk))
    hold_force H hR ho hT (elem_good hR hl.1 ht)
  | .pick hx _ _ ht ho => fun hg hF =>
    have hl := hR.operand hg (Or.inr (Or.inl hx))
    have hT := hold_elem H hR ht hl.1 hF
    hold_force H hR ho hT (elem_good hR hl.1 ht)
  | .pickFree _ _ _ hv => fun _ _ => rigid_out hv
  | .product h₁ hp ho => fun hg hF =>
    hold_mayOut H hR ho (hR.body hg (rfl : (Expr.product _ _).bodyOp? = some (_, _))).1
      (HoldF.extend hF (HoldT.pending hF) (H.pend rfl ⟨_, h₁, hp⟩ hF))
  | .changing _ _ hv => fun _ _ => rigid_out hv
termination_by structural h

/-- **The elements of a good place in a frame that satisfies `C` satisfy `C`.** -/
theorem hold_elem (H : WorldCheck w A C) (hR : RankedWorld w A) {π : Place} {t : Thunk}
    (h : ElemFrom w π t) : GoodP w A π → HoldF C π.frame → HoldT C t :=
  match h with
  | .list hm hv ht => fun hg hF => HoldV.asList_inv (hold_mayOut H hR hm hg hF) hv _ ht
  | .map h₁ hp => fun _ hF =>
    HoldT.pending (HoldF.extend hF (HoldT.pending hF) (H.pend rfl ⟨_, h₁, hp⟩ hF))
  | .pass hr _ ht => fun hg hF =>
    hold_elem H hR ht (hR.read hg hr).1 (hold_mayRead H hR hr hg hF)
  | .member hj _ _ hr ht => fun hg hF =>
    have hJ := HoldV.inst_inv (hold_mayOut H hR hj (hR.project hg).1 hF)
    hold_elem H hR ht (hR.read hg hr).1 (hJ.frame _)
  | .picked hx h₁ hp hl ht => fun hg hF =>
    have hl' := hR.operand hg (Or.inr (Or.inl hx))
    have hΨ := pending_frame (hold_elem H hR hl hl'.1 hF)
    hold_elem H hR ht (hR.read hg (ElemReads.picked_read hx h₁ hp hl)).1 hΨ
  | @ElemFrom.head _ Φ l e Ψ v ts o t hl hv ho ht => fun hg hF =>
    have hv' := HoldV.asList_inv
      (hold_mayOut H hR hl (hR.operand hg (Or.inr (Or.inl rfl))).1 hF) hv
    hold_elem H hR ht (hR.read hg (ElemReads.head_read hl hv ho).2).1
      (pending_frame (hv' (.pending e Ψ) (by simp)))
  | .tail hl hv hlt ho ht => fun hg hF =>
    have hv' := HoldV.asList_inv
      (hold_mayOut H hR hl (hR.operand hg (Or.inr (Or.inl rfl))).1 hF) hv
    hold_elem H hR ht (hR.read hg (ElemReads.tail_read hl hv hlt ho).2).1
      (pending_frame (hv' _ (List.mem_of_getLast? hlt)))
  | .found hl hv hk hf hc hch ho ht => fun hg hF =>
    have hrs := hR.step hg (ElemReads.found_aStep hl hv hk hf hc hch)
      (ElemReads.single_reads ho _)
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hrs _ (by simp)).1 hF) hv
    hold_elem H hR ht (hrs _ (by simp)).1 (pending_frame (hv' _ (List.mem_of_getElem? hk)))
  | .fallback hb hr ho ht => fun hg hF =>
    hold_elem H hR ht (hR.read hg (ElemReads.fallback_read hb hr ho)).1 hF
termination_by structural h

/-- **The places that a good place in a frame that satisfies `C` reads are in frames that satisfy
`C`.** -/
theorem hold_mayRead (H : WorldCheck w A C) (hR : RankedWorld w A) {π ρ : Place}
    (h : MayRead' w π ρ) : GoodP w A π → HoldF C π.frame → HoldF C ρ.frame :=
  match h with
  | .step hA hr hρ => fun hg hF =>
    have hrs := hR.step hg hA hr
    (hold_aStep H hR hA hg hF (fun r h => (hrs r h).1)
      (fun r h hFr hnc _ hM _ hv j _ ht op b hbo =>
        H.list (j := j) (hrs r h).1 hFr hnc (hr r h _ hM) hv ht op b hbo)
      (fun r h hFr o' hM => hold_mayOut H hR (hr r h o' hM) (hrs r h).1 hFr)).2 _ hρ
  | .listOf _ _ => fun _ hF => hF
  | .body hb h₁ hp => fun _ hF => HoldF.extend hF (HoldT.pending hF) (H.pend hb ⟨_, h₁, hp⟩ hF)
  | .element hk ht => fun hg hF =>
    pending_frame (hold_elem H hR ht (hR.element hg hk).1 (pending_frame (bound_frame hF hk)))
  | .pick hx _ _ ht => fun hg hF =>
    pending_frame (hold_elem H hR ht (hR.operand hg (Or.inr (Or.inl hx))).1 hF)
  | .keyElem hx _ _ ht => fun hg hF =>
    pending_frame (hold_elem H hR ht (hR.operand hg (Or.inr (Or.inr hx))).1 hF)
  | .keyPlace hx _ _ ht hj hk hρ => fun hg hF =>
    have hl := hR.operand hg (Or.inr (Or.inr hx))
    have hT := hold_elem H hR ht hl.1 hF
    have hJ := HoldV.inst_inv (hold_force H hR hj hT (elem_good hR hl.1 ht))
    keyPlaces_sit hJ hk _ hρ
  | .supplied hb hD hm hr hsh hf hu hρ => fun hg _ =>
    hold_unit H hR hu
      (fun r h => (hR.read hg (ρ := r) (MayRead'.supplied hb hD hm hr hsh hf hu h)).1) _ hρ
termination_by structural h

end

end Hold

end World

end FrameHold

end Lemma.Ir
