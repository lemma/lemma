module
public import Proofs.QueryOutcomeFrameHold

/-! Part OE of goal 5, run 27, step (1): **the frame-hold lemma with the owners of frames**
(`FrameOwn`).

`FrameHold.Check` sees the instances in a value and the binders of its frames, but not the member a
frame belongs to: a frame with no binder (a list literal element `⟨I.frame Y, v⟩`) shows only its
instance. The check here has a third part, `own`, asked of the instance and the owner of every frame
(`HoldF.mk`); it is kept by every rule of `Step` that makes or extends a frame of its own place
(`HoldF.extend` keeps the instance and the owner). A new owner pair comes only from a read in another
member: a name (`Φ.instance.frame l`), a projection (`j.frame l`) and the key members of a keyed
operation (`keyPlaces`); `step_hold` (in `QueryOutcomeFrameOwnStep`) asks `own` there as premises.
The places that a unit or a supplied amount reads along a path (`PathsReadW`, `sizePlaces`) carry no
binder into the outcome (an amount or a violation), so they are not followed: `step_hold` concludes
`HoldF` of the reads that the outcome flows from (`Place.Flows`) only.

With `own := fun _ _ => True` the check is `FrameHold.Check`. Existing users keep the two-field check;
this file is separate. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FrameOwn

open ListKeysProof

/-! ## A predicate on the instances, the owners and the binders of frames -/

/-- What a predicate on values checks: every instance in a value, the instance and the owner of every
frame, and every binder of a frame. -/
structure Check where
  inst : Instance → Prop
  /-- The binder: the frame outside it, its operator, its thunk and its position. -/
  bind : Frame → Expr → Thunk → Nat → Prop
  /-- The instance and the owner of a frame. -/
  own : Instance → Option Nat → Prop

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

/-- A frame satisfies `C` when `C.own` holds of its instance and owner, its instance and its binders
satisfy `C`, and `C.bind` holds of each binder with the frame outside it, its operator and its
position. -/
inductive HoldF (C : Check) : Frame → Prop where
  | mk {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {o : Option Nat} :
      C.own i o → HoldI C i → (∀ b ∈ bs, HoldT C b.1.1) →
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

theorem HoldF.owns {Φ : Frame} (h : HoldF C Φ) : C.own Φ.instance Φ.owner := by
  cases h with | mk ho _ => exact ho

theorem HoldF.instance' {Φ : Frame} (h : HoldF C Φ) : HoldI C Φ.instance := by
  cases h with | mk _ hi _ => exact hi

theorem HoldF.bound {Φ : Frame} (h : HoldF C Φ) : ∀ b ∈ Φ.bound, HoldT C b.1.1 := by
  cases h with | mk _ _ hb => exact hb

theorem HoldF.binds {Φ : Frame} (h : HoldF C Φ) :
    ∀ (k : Nat) (b : (Thunk × Nat) × Expr), Φ.bound[k]? = some b →
      C.bind (outside Φ.instance Φ.bound Φ.owner k) b.2 b.1.1 b.1.2 := by
  cases h with | mk _ _ _ hb => exact hb

theorem HoldF.of_parts {Φ : Frame} (ho : C.own Φ.instance Φ.owner) (hi : HoldI C Φ.instance) (hb : ∀ b ∈ Φ.bound, HoldT C b.1.1)
    (hc : ∀ (k : Nat) (b : (Thunk × Nat) × Expr), Φ.bound[k]? = some b →
      C.bind (outside Φ.instance Φ.bound Φ.owner k) b.2 b.1.1 b.1.2) : HoldF C Φ := by
  cases Φ with | mk i bs o => exact HoldF.mk ho hi hb hc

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
  refine HoldF.mk h.owns h.instance' ?_ ?_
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

theorem HoldI.frame {i : Instance} (h : HoldI C i) {l : Nat} (ho : C.own i (some l)) :
    HoldF C (i.frame l) :=
  HoldF.mk ho h (by simp) (by simp)

theorem HoldI.frameOf {i : Instance} (h : HoldI C i) {l : Option Nat} (ho : C.own i l) :
    HoldF C (i.frameOf l) :=
  HoldF.mk ho h (by simp) (by simp)

theorem HoldI.sizeFrame {i : Instance} (h : HoldI C i) (ho : C.own i none) : HoldF C i.sizeFrame :=
  HoldF.mk ho h (by simp) (by simp)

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

end FrameOwn

end Lemma.Ir
