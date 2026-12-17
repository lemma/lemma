module
public import Proofs.SizeOut
public import Proofs.Stability
public import Proofs.ListKeys
public import Proofs.SiteInv

/-! The instance of the frame of every place of a swept answer is at the site of its path
(`Site`): the closure invariant that theorem 7 needs. It is proven as `ListKeys` proves that
no ready thunk holds a bad keyed table: a predicate on the values, the thunks, the instances and the
frames, kept by the rule of every place, and then carried to every entry that is swept or read by a
later one. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FramesSitedProof

open ListKeysProof

/-! ## A predicate on the instances and the binders of frames -/

/-- What a predicate on values checks: every instance in a value, and every binder of a frame
together with the instance of the frame. -/
structure Check where
  inst : Instance → Prop
  bind : Instance → Thunk → Prop

mutual

/-- A value satisfies `C` when every instance in it, through ranges, lists, keyed tables and the
frames of pending thunks, satisfies `C.inst`, and every binder of those frames satisfies `C.bind`
with the instance of its frame. -/
inductive HoldV (C : Check) : Value → Prop where
  | bool (b : Bool) : HoldV C (.bool b)
  | num (q : ℚ) : HoldV C (.num q)
  | radical (x : Radical) (d : Dimension) : HoldV C (.radical x d)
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
each binder with the instance. -/
inductive HoldF (C : Check) : Frame → Prop where
  | mk {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {o : Option Nat} :
      HoldI C i → (∀ b ∈ bs, HoldT C b.1.1) → (∀ b ∈ bs, C.bind i b.1.1) →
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

/-- The check of `G` at the definition and the path of every instance, with no check of binders. -/
def Check.site (G : Nat → Key → Prop) : Check :=
  ⟨fun i => G i.definition i.path, fun _ _ => True⟩

/-- A value satisfies `G` when every instance in it, through ranges, lists, keyed tables and the
frames of pending thunks, satisfies `G` at its definition and its path. -/
abbrev AtV (G : Nat → Key → Prop) : Value → Prop := HoldV (Check.site G)

abbrev AtT (G : Nat → Key → Prop) : Thunk → Prop := HoldT (Check.site G)

/-- An instance satisfies `G` when `G` holds at its definition and its path, and its arguments
satisfy `G`. -/
abbrev AtI (G : Nat → Key → Prop) : Instance → Prop := HoldI (Check.site G)

abbrev AtF (G : Nat → Key → Prop) : Frame → Prop := HoldF (Check.site G)

/-- An outcome satisfies `G`: a violation, or a value that satisfies `G`. -/
abbrev AtO (G : Nat → Key → Prop) : Outcome → Prop := HoldO (Check.site G)

/-- A memo keeps `G`: a place in a frame that satisfies `G` has an outcome that satisfies `G`. -/
abbrev SoundAt (G : Nat → Key → Prop) (M : Memo) : Prop := SoundHold (Check.site G) M

section Site

variable {G : Nat → Key → Prop}

theorem AtV.list {ts : List Thunk} (h : ∀ t ∈ ts, AtT G t) : AtV G (.list ts) := HoldV.list h

theorem AtV.inst {i : Instance} (h : AtI G i) : AtV G (.inst i) := HoldV.inst h

theorem AtT.ready {v : Value} (h : AtV G v) : AtT G (.ready v) := HoldT.ready h

theorem AtT.pending {e : Expr} {Φ : Frame} (h : AtF G Φ) : AtT G (.pending e Φ) := HoldT.pending h

theorem AtI.mk {d : Nat} {p : Key} {args : List (Nat × Thunk)} (h : G d p)
    (ha : ∀ a ∈ args, AtT G a.2) : AtI G (.mk d p args) := HoldI.mk h ha

theorem AtF.mk {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {o : Option Nat} (hi : AtI G i)
    (hb : ∀ b ∈ bs, AtT G b.1.1) : AtF G (.mk i bs o) := HoldF.mk hi hb (fun _ _ => trivial)

end Site

/-- The site of a path: the evidence gives the path no other definition than `d`. -/
abbrev Sited (ev : Evidence) (d : Nat) (p : Key) : Prop := ∀ d', ev.site p = some d' → d' = d

/-- A value is sited when every instance in it, through ranges, lists, keyed tables and the frames
of pending thunks, is at the site of its path. -/
abbrev SitV (ev : Evidence) : Value → Prop := AtV (Sited ev)

/-- An instance is sited when the evidence gives its path no other definition than its own, and its
arguments are sited. -/
abbrev SitI (ev : Evidence) : Instance → Prop := AtI (Sited ev)

abbrev SitF (ev : Evidence) : Frame → Prop := AtF (Sited ev)

/-- An outcome is clean: a violation, or a clean value. -/
abbrev SitO (ev : Evidence) : Outcome → Prop := AtO (Sited ev)

/-- A memo is clean: a place in a clean frame has a clean outcome. -/
abbrev SoundSit (ev : Evidence) (M : Memo) : Prop := SoundAt (Sited ev) M

theorem HoldF.instance' {Φ : Frame} (h : HoldF C Φ) : HoldI C Φ.instance := by
  cases h with | mk hi _ => exact hi

theorem HoldF.bound {Φ : Frame} (h : HoldF C Φ) : ∀ b ∈ Φ.bound, HoldT C b.1.1 := by
  cases h with | mk _ hb => exact hb

theorem HoldF.binds {Φ : Frame} (h : HoldF C Φ) : ∀ b ∈ Φ.bound, C.bind Φ.instance b.1.1 := by
  cases h with | mk _ _ hb => exact hb

theorem HoldF.of_parts {Φ : Frame} (hi : HoldI C Φ.instance) (hb : ∀ b ∈ Φ.bound, HoldT C b.1.1)
    (hc : ∀ b ∈ Φ.bound, C.bind Φ.instance b.1.1) : HoldF C Φ := by
  cases Φ with | mk i bs o => exact HoldF.mk hi hb hc

theorem HoldF.binder {Φ : Frame} {k : Nat} {t : Thunk} (h : HoldF C Φ) (hk : Φ.binders[k]? = some t) :
    HoldT C t := by
  have hm : t ∈ Φ.binders := List.mem_of_getElem? hk
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  exact h.bound b hb

/-- A frame extended by a binder that satisfies `C` and `C.bind` with the instance of the frame. -/
theorem HoldF.extend {op : Expr} {Φ : Frame} (h : HoldF C Φ) {t : Thunk} (ht : HoldT C t)
    (hc : C.bind Φ.instance t) (j : Nat) : HoldF C (Φ.extend op t j) := by
  refine HoldF.of_parts h.instance' ?_ ?_
  · intro b hb
    simp only [Frame.extend, Frame.bound] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ht
    · exact h.bound b hb
  · intro b hb
    simp only [Frame.extend, Frame.bound] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hc
    · exact h.binds b hb

theorem AtF.extend {G : Nat → Key → Prop} {op : Expr} {Φ : Frame} (h : AtF G Φ) {t : Thunk}
    (ht : AtT G t) (j : Nat) : AtF G (Φ.extend op t j) :=
  HoldF.extend h ht trivial j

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
  | num | radical => simp [Value.asList?] at hv
  | amt => simp [Value.asList?] at hv
  | text => simp [Value.asList?] at hv
  | range => simp [Value.asList?] at hv
  | inst => simp [Value.asList?] at hv

theorem AtV.asList_inv {G : Nat → Key → Prop} {v : Value} {ts : List Thunk} (h : AtV G v)
    (hv : v.asList? = some ts) : ∀ t ∈ ts, AtT G t :=
  HoldV.asList_inv h hv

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
  | .radical x d, _ => .radical x d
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
    (hF : HoldF C Φ) : (∀ t ∈ ts, HoldT C t) → (∀ t ∈ ts, C.bind Φ.instance t) →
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
    · exact hF.extend (hts t (by simp)) (hcs t (by simp)) k
    · exact h2 r hr
  | isFalse hc hr ih =>
    rename_i k t rest rs o
    intro hts hcs
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => hcs t' (List.mem_cons_of_mem _ ht'))
    refine ⟨ih1, ?_⟩
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hF.extend (hts t (by simp)) (hcs t (by simp)) k
    · exact ih2 r hr'
  | other hc hn =>
    rename_i k t rest o
    intro hts hcs
    refine ⟨HoldO.noValue hn, ?_⟩
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact hF.extend (hts t (by simp)) (hcs t (by simp)) k

theorem finds_sit {G : Nat → Key → Prop} {c : Ctx} {M : Memo} (hM : SoundAt G M) {Φ : Frame}
    {cond : Expr} {k : Nat} {ts : List Thunk} {rs : List Place} {o : Outcome}
    (h : Finds c M op Φ cond k ts rs o) (hF : AtF G Φ) :
    (∀ t ∈ ts, AtT G t) → AtO G o ∧ ∀ r ∈ rs, AtF G r.frame :=
  fun hts => finds_hold hM h hF hts (fun _ _ => trivial)

theorem elementPlaces_hold {op : Expr} {Φ : Frame} (hF : HoldF C Φ) {ts : List Thunk}
    (hts : ∀ t ∈ ts, HoldT C t) (hcs : ∀ t ∈ ts, C.bind Φ.instance t) (e : Expr) :
    ∀ r ∈ elementPlaces op Φ ts e, HoldF C r.frame := by
  intro r hr
  unfold elementPlaces at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
  exact hF.extend (hts _ (List.getElem_mem hi)) (hcs _ (List.getElem_mem hi)) _

theorem elementPlaces_sit {G : Nat → Key → Prop} {op : Expr} {Φ : Frame} (hF : AtF G Φ)
    {ts : List Thunk} (hts : ∀ t ∈ ts, AtT G t) (e : Expr) :
    ∀ r ∈ elementPlaces op Φ ts e, AtF G r.frame :=
  elementPlaces_hold hF hts (fun _ _ => trivial) e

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
  rcases sizeOut_cases h with rfl | ⟨r, rfl⟩
  · exact hoe
  · exact HoldO.raise _ _ _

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
  | [l, v], h =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hts, h⟩ := Option.map_eq_some_iff.mp h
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
  split at h
  · split at h
    · exact symbolicAmount_elim h HoldO.violation HoldV.amt HoldV.radical
    · contradiction
  rename_i qs _
  have hro := h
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
  split at h
  · split at h
    · exact symbolicAmount_elim h HoldO.violation HoldV.amt HoldV.radical
    · contradiction
  rename_i qs _
  have hro := h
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

theorem SitI.site_inv {ev : Evidence} {i : Instance} (h : SitI ev i) :
    ∀ d, ev.site i.path = some d → d = i.definition :=
  HoldI.holds h

/-! ## The application that makes an instance -/

theorem children_flag_none {F : Nat} {b : Bool} {a : Ann} {e : Expr} (h : e.bodyOp? = none) :
    ∀ c ∈ Expr.children F b a e, c.2.2.2 = b := by
  intro c hc
  unfold Expr.children at hc
  simp only [h] at hc
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
  rfl

theorem children_operand {F : Nat} {b : Bool} {a : Ann} {e l bd : Expr} {al ab : Ann}
    (hb : e.bodyOp? = some (l, bd)) (hp : a.parts = [al, ab]) :
    (l, al, F, b) ∈ Expr.children F b a e := by
  unfold Expr.children
  simp [hb, Expr.parts_of_bodyOp hb, hp]

theorem children_body {F : Nat} {b : Bool} {a : Ann} {e l bd : Expr} {al ab : Ann}
    (hb : e.bodyOp? = some (l, bd)) (hp : a.parts = [al, ab]) :
    (bd, ab, al.total + F, true) ∈ Expr.children F b a e := by
  unfold Expr.children
  simp [hb, Expr.parts_of_bodyOp hb, hp]

/-- An occurrence in the scope of its definition with no binders is one that no list operator's body
holds. -/
theorem occ_flag {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (h : Occ P A d Γ ns e a) :
    ¬ e.IsSizeOf → ∃ D, P.definitions[d]? = some D ∧ ∃ r ∈ D.roots A d, ∃ (F : Nat) (b : Bool),
      (e, F, b, a) ∈ Expr.occ 0 r.2 r.1 ∧ (ns = [] → b = false) := by
  have hne : ∀ {e : Expr} {p : Expr}, p ∈ e.parts → ¬ e.IsSizeOf := by
    intro e p hp hs
    cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp
  induction h with
  | @member D m hD hm =>
    intro _
    exact ⟨D, hD, (m.expr, A.member d m.label),
      Definition.mem_roots.mpr (Or.inl ⟨m, hm, rfl⟩), 0, false,
      by simp [Expr.occ, Expr.occFuel_succ], fun _ => rfl⟩
  | sizeOf hD ht hr => intro hs; exact absurd trivial hs
  | @size D t r hD ht hr =>
    intro _
    exact ⟨D, hD, (r.size, A.size d t.measure r.name),
      Definition.mem_roots.mpr (Or.inr ⟨t, ht, r, hr, rfl⟩), 0, false,
      by simp [Expr.occ, Expr.occFuel_succ], fun _ => rfl⟩
  | @part Γ ns e p a pa ho hp hn hg ih =>
    intro _
    obtain ⟨D, hD, r, hr, F, b, hm, hfl⟩ := ih (hne (List.of_mem_zip hp).1)
    obtain ⟨c, hc, h1, h2⟩ := Expr.children_cover (F := F) (b := b) hp
    have := Expr.mem_occ_child hm hc
    simp only at h1 h2
    rw [h1, h2] at this
    exact ⟨D, hD, r, hr, c.2.2.1, c.2.2.2, this,
      fun hns => by rw [children_flag_none hn c hc]; exact hfl hns⟩
  | @operand Γ ns e l b a al ab ho hb hp ih =>
    intro _
    have hmem : (l, al) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, hD, r, hr, F, bb, hm, hfl⟩ := ih (hne (List.of_mem_zip hmem).1)
    have := Expr.mem_occ_child hm (children_operand (F := F) (b := bb) hb hp)
    exact ⟨D, hD, r, hr, F, bb, this, hfl⟩
  | @body Γ ns e l b a al ab E ho hb hp hT T₀ hb' ih =>
    intro _
    have hmem : (l, al) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, hD, r, hr, F, bb, hm, hfl⟩ := ih (hne (List.of_mem_zip hmem).1)
    have := Expr.mem_occ_child hm (children_body (F := F) (b := bb) hb hp)
    exact ⟨D, hD, r, hr, al.total + F, true, this, fun h => absurd h (by simp)⟩
  | @fallback Γ ns l fb a pa f ho hp ih =>
    intro _
    obtain ⟨D, hD, r, hr, F, b, hm, hfl⟩ := ih (by simp [Expr.IsSizeOf])
    have hp' : (f, pa) ∈ (Expr.given l fb).parts.zip a.parts := by simpa [Expr.parts] using hp
    obtain ⟨c, hc, h1, h2⟩ := Expr.children_cover (F := F) (b := b) hp'
    have := Expr.mem_occ_child hm hc
    simp only at h1 h2
    rw [h1, h2] at this
    have hn : (Expr.given l fb).bodyOp? = none := by simp [Expr.bodyOp?]
    exact ⟨D, hD, r, hr, c.2.2.1, c.2.2.2, this,
      fun hns => by rw [children_flag_none hn c hc]; exact hfl hns⟩

theorem filterMap_nodup_inj {α β : Type} {g : α → Option β} {l : List α}
    (hn : (l.filterMap g).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) {b : β}
    (gx : g x = some b) (gy : g y = some b) : x = y := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · have hb : b ∈ l.filterMap g := List.mem_filterMap.mpr ⟨y, hy', gy⟩
      rw [List.filterMap_cons_some gx] at hn
      exact absurd hb (List.nodup_cons.mp hn).1
    · have hb : b ∈ l.filterMap g := List.mem_filterMap.mpr ⟨x, hx', gx⟩
      rw [List.filterMap_cons_some gy] at hn
      exact absurd hb (List.nodup_cons.mp hn).1
    · refine ih ?_ hx' hy'
      cases hz : g z with
      | none => rw [List.filterMap_cons_none hz] at hn; exact hn
      | some w => rw [List.filterMap_cons_some hz] at hn; exact (List.nodup_cons.mp hn).2

/-- The instance that an application makes is at the site of its path. -/
theorem apply_sited {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {f n : Nat} {args : List (Nat × Expr)} (hFr : Framed c A ⟨Φ, .apply f n args⟩)
    (hF : SitF c.evidence Φ) :
    ∀ d', c.evidence.site
      (Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position) = some d' →
      d' = f := by
  intro d' hsite
  by_cases hpos : Φ.positions = []
  · rw [hpos, List.map_nil, List.append_nil] at hsite
    obtain ⟨d0, l, args', hs0, hap⟩ := site_app_inv (Ctx.sitesRight c) hsite
    have hd0 : d0 = Φ.instance.definition := SitI.site_inv hF.instance' d0 hs0
    obtain ⟨d1, Γ, a, ns, hFT, hocc, -⟩ := hFr
    have hΓ : Γ.definition = d1 := infra.occDefinition c.prog A d1 Γ ns _ a hocc
    cases hFT with
    | mk hw hi hd hl hn hb =>
      have hdd : Φ.instance.definition = d1 := hd.trans hΓ
      have hbound : Φ.bound = [] := List.map_eq_nil_iff.mp hpos
      have hbl : Φ.binders = [] := by simp [Frame.binders, hbound]
      have hns : ns = [] := by
        have h1 : Γ.binders.length = 0 := by rw [← hl, hbl]; rfl
        rw [h1] at hn
        exact List.length_eq_zero_iff.mp hn
      obtain ⟨D, hD, r, hr, F, b, hm, hflag⟩ := occ_flag hocc (by simp [Expr.IsSizeOf])
      have hb : b = false := hflag hns
      subst hb
      have hd01 : d0 = d1 := hd0.trans hdd
      subst hd01
      obtain ⟨D', hD', r', hr', hr'l, o, ho, hofl, hoe, -⟩ :=
        (hS.agrees.2.2 d0 n l (.apply d' n args')).mp hap
      have hDD : D' = D := by
        rw [hD] at hD'
        exact (Option.some.inj hD').symm
      subst hDD
      have hnd := hS.planned.haccepted.hscope.1 d0 D' hD
      unfold Definition.names at hnd
      have hx : ((Expr.apply f n args), F, false, a) ∈ D'.occs A d0 0 :=
        List.mem_flatMap.mpr ⟨r, hr, hm⟩
      have hy : o ∈ D'.occs A d0 0 :=
        List.mem_flatMap.mpr ⟨r'.2, List.mem_map.mpr ⟨r', hr', rfl⟩, ho⟩
      have gx : (fun (o : Expr × Nat × Bool × Ann) =>
          match o.1 with
          | .apply _ n _ => some n
          | _ => none) (Expr.apply f n args, F, false, a) = some n := rfl
      have gy : (fun (o : Expr × Nat × Bool × Ann) =>
          match o.1 with
          | .apply _ n _ => some n
          | _ => none) o = some n := by
        simp only [hoe]
      have := filterMap_nodup_inj hnd hx hy gx gy
      rw [← this] at hoe
      simp only [Expr.apply.injEq] at hoe
      exact hoe.1.symm
  · exact (site_pos_none (Ctx.sitesRight c) hpos hsite).elim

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
    (hbind : ∀ l v ts, M ⟨π.frame, l⟩ = some (.val v) → v.asList? = some ts →
      ∀ t ∈ ts, C.bind π.frame.instance t)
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
  | name hD hm h =>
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
    exact HoldT.pending (hF.extend (hts _ (List.getElem_mem hi)) (hbind _ _ _ hl hva _ (List.getElem_mem hi)) _)
  | mapNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | filter hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_hold (op := op) hF hts (hbind _ _ _ hl hva)
    refine ⟨strict_sit ho (gets_sit hM h (hep _ _)) ?_, ?_⟩
    · intro vs _ hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact HoldV.list (fun t ht => hts t (keep_sub t ht))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact hep _ _ r hr
  | filterNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | sort hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_hold (op := op) hF hts (hbind _ _ _ hl hva)
    refine ⟨strict_sit ho (gets_sit hM h (hep _ _)) ?_, ?_⟩
    · intro vs _ hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact HoldV.list (fun t ht => hts t (sortThunks_sub t ht))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact hep _ _ r hr
  | sortNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | find hl hva h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := finds_hold hM h hF hts (hbind _ _ _ hl hva)
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | findNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | any hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, -⟩ := getJunction_sit hM h (elementPlaces_hold hF hts (hbind _ _ _ hl hva) _)
    refine ⟨junction_sit ho, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | anyNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | all hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, -⟩ := getJunction_sit hM h (elementPlaces_hold hF hts (hbind _ _ _ hl hva) _)
    refine ⟨junction_sit ho, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | allNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | sum hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_hold (op := op) hF hts (hbind _ _ _ hl hva)
    refine ⟨strict_sit ho (gets_sit hM h (hep _ _)) (fun vs _ hf => sumOut_sit hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hep _ _ r hr
  | sumNone hl hn => exact ⟨HoldO.noValue hn, by simp [hF]⟩
  | product hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_hold (op := op) hF hts (hbind _ _ _ hl hva)
    refine ⟨strict_sit ho (gets_sit hM h (hep _ _))
      (fun vs hvs hf => productOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hep _ _ r hr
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

/-- The rule of a place in a frame that satisfies `G`, read in a memo that keeps `G`, gives an
outcome that satisfies `G` and reads places in frames that satisfy `G`, when `G` holds at the root
and at the instance that an application or a row of the place makes. -/
theorem step_at {G : Nat → Key → Prop} {c : Ctx} {M : Memo} {π : Place} (hroot : G c.prog.root [])
    (happ : ∀ f n args, π.expr = .apply f n args →
      G f (π.frame.instance.path ++ [.application n] ++ π.frame.positions.map Segment.position))
    (hrow : ∀ l D m dd, c.prog.definitions[π.frame.instance.definition]? = some D →
      D.member l = some m → (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) →
      ∀ j : Nat, G dd (π.frame.instance.path ++ [.label l, .position (j + 1)]))
    (hM : SoundAt G M) {rs : List Place} {o : Outcome}
    (hF : AtF G π.frame) (h : Step c M π rs o) :
    AtO G o ∧ ∀ r ∈ rs, AtF G r.frame :=
  step_hold hroot happ (fun l _ D m dd _ _ hD hm hT _ _ j _ => hrow l D m dd hD hm hT j)
    (fun _ _ _ _ _ _ _ => trivial) hM hF h

/-- The rule of a place in a sited frame, read in a sited memo, gives a sited outcome and reads
places in sited frames. -/
theorem step_sit {c : Ctx} {A : Annotations} {L : Limits} {M : Memo} (hS : Setup c A L)
    (hM : SoundSit c.evidence M) {π : Place} {rs : List Place} {o : Outcome}
    (hFr : FramedG c A π) (hF : SitF c.evidence π.frame) (h : Step c M π rs o) :
    SitO c.evidence o ∧ ∀ r ∈ rs, SitF c.evidence r.frame := by
  obtain ⟨Φ, e⟩ := π
  change SitF c.evidence Φ at hF
  refine step_at (fun d h => site_nil (Ctx.sitesRight c) h) ?_ ?_ hM hF h
  · intro f n args he
    change e = .apply f n args at he
    subst he
    have hFr' : Framed c A ⟨Φ, .apply f n args⟩ := by
      rcases hFr with h | ⟨m, u, j, hp, _⟩
      · exact h
      · cases hp
    exact apply_sited hS hFr' hF
  · intro l D m dd hD hm hT j d' hsite
    obtain ⟨d0, D0, m0, hd0, hD0, hm0, ht0⟩ := site_row_inv (Ctx.sitesRight c) hsite
    have hdef : d0 = Φ.instance.definition := by
      have := SitI.site_inv hF.instance' d0 hd0
      exact this
    rw [hdef] at hD0
    have e1 := hD0.symm.trans hD
    cases e1
    have e2 := hm0.symm.trans hm
    cases e2
    rcases hT with h1 | h1 <;> rcases ht0 with h2 | h2
    · rw [h1] at h2
      exact (Finset.singleton_inj.mp (Elem.inst.inj (Ty.list.inj h2))).symm
    · rw [h1] at h2
      cases h2
    · rw [h1] at h2
      cases h2
    · rw [h1] at h2
      exact (Elem.row.inj (Ty.list.inj h2)).symm

/-! ## Every entry of a reachable answer is in a clean frame -/

/-- A memo of the prefixes of an answer keeps `C` when the rule of each entry, in a frame that
satisfies `C` and read in the memo of the entries before it when that keeps `C`, gives an outcome
that satisfies `C`. -/
theorem soundHold_take' {es : List Entry}
    (hstep : ∀ i e, es[i]? = some e → SoundHold C (Memo.ofEntries (es.take i)) →
      HoldF C e.place.frame → HoldO C e.outcome) :
    ∀ i, SoundHold C (Memo.ofEntries (es.take i)) := by
  intro i
  induction i with
  | zero =>
    intro π o h
    simp [Memo.ofEntries] at h
  | succ i ih =>
    by_cases hi : i < es.length
    · have he : es[i]? = some es[i] := by simp [hi]
      rw [List.take_add_one, he]
      intro π o hπ hF
      simp only [Option.toList_some] at hπ
      rcases Memo.ofEntries_snoc hπ with h1 | ⟨h1, h2⟩
      · exact ih π o h1 hF
      · subst h1
        subst h2
        exact hstep i es[i] he ih hF
    · have h1 : es.length ≤ i := by omega
      rw [List.take_of_length_le h1] at ih
      rw [List.take_of_length_le (by omega)]
      exact ih

theorem soundSit_take' {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ i, SoundSit c.evidence (Memo.ofEntries (es.take i)) :=
  soundHold_take' fun i e he hM hF =>
    (step_sit hS hM (framed_all' hS hA hall e (List.mem_of_getElem? he)) hF (hA.2 i e he)).1

theorem soundSit_take {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hL : SweepLaw c (c.prog.bound A L.rows) es) :
    ∀ i, SoundSit c.evidence (Memo.ofEntries (es.take i)) :=
  soundSit_take' hS hL.1 hL.placedIn

theorem root_sit {ev : Evidence} {c : Ctx} (hroot : ∀ d, ev.site [] = some d → d = c.prog.root)
    {π : Place} (h : c.RootPlace π) : SitF ev π.frame := by
  obtain ⟨D, m, hD, hm, rfl⟩ := h
  exact (AtI.mk hroot (by simp) : SitI ev c.rootInstance).frame _

theorem HoldT.frame_of_eq {t : Thunk} {e : Expr} {Φ : Frame} (h : HoldT C t)
    (he : t = .pending e Φ) : HoldF C Φ := by
  subst he
  cases h with
  | pending hf => exact hf

theorem HoldT.value_of_eq {t : Thunk} {v : Value} (h : HoldT C t) (he : t = .ready v) :
    HoldV C v := by
  subst he
  cases h with
  | ready hv => exact hv

theorem HoldV.inst_of_eq {v : Value} {j : Instance} (h : HoldV C v) (hj : v = .inst j) :
    HoldI C j := by
  subst hj
  exact h.inst_inv

/-- Frames that satisfy `C` are kept by every way that `PlacedIn` reaches a place, when the root
instance satisfies `C`, the rule of each entry keeps `C` (`step_hold`), and `C.bind` holds of the
elements of the list of a list operator with the instance of its frame. -/
theorem placedIn_hold {c : Ctx} {es : List Entry} (hroot : HoldI C c.rootInstance)
    (hstep : ∀ i e, es[i]? = some e → SoundHold C (Memo.ofEntries (es.take i)) →
      HoldF C e.place.frame → HoldO C e.outcome ∧ ∀ r ∈ e.reads, HoldF C r.frame)
    (helem : ∀ (Φ : Frame) (e l b : Expr) (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat),
      HasEntry es ⟨Φ, e⟩ → HoldF C Φ → e.bodyOp? = some (l, b) →
      Memo.ofEntries es ⟨Φ, l⟩ = some (.val v) → v.asList? = some ts → ts[j]? = some t →
      C.bind Φ.instance t) :
    PlacedInd c es (fun π => HoldF C π.frame) (HoldV C) := by
  have hfull : SoundHold C (Memo.ofEntries es) := by
    have := soundHold_take' (fun i e he hM hF => (hstep i e he hM hF).1) es.length
    rwa [List.take_length] at this
  refine
    { root := fun π hr => ?_
      part := fun Φ e p _ hP _ => hP
      element := ?_
      read := fun i e hi hP r hr =>
        (hstep i e hi (soundHold_take' (fun i e he hM hF => (hstep i e he hM hF).1) i) hP).2 r hr
      list := fun π ts t e Φ hP hv ht he => ((hfull _ _ hv hP).list_inv _ ht).frame_of_eq he
      value := fun π v hP hv => hfull _ _ hv hP
      ready := fun ts t v hQ ht hr => (hQ.list_inv _ ht).value_of_eq hr
      row := fun rows j ks hQ hr => HoldV.inst (hQ.keyed_inv.1 _ hr)
      inst := fun j D m hQ _ _ => hQ.inst_inv.frame _
      size := fun j D t r hQ _ _ _ => hQ.inst_inv.sizeFrame }
  · obtain ⟨D, m, -, -, rfl⟩ := hr
    exact hroot.frame _
  intro Φ e l b v ts t j hE hP hb hl hv ht
  have hV : HoldV C v := hfull ⟨Φ, l⟩ _ hl hP
  exact hP.extend (hV.asList_inv hv t (List.mem_of_getElem? ht))
    (helem Φ e l b v ts t j hE hP hb hl hv ht) _

/-- Every entry of an answer each of which is of `PlacedIn` or read by a later entry is in a frame
that satisfies `C`, under the premises of `placedIn_hold`. -/
theorem hold_all' {c : Ctx} {es : List Entry} (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (hroot : HoldI C c.rootInstance)
    (hstep : ∀ i e, es[i]? = some e → SoundHold C (Memo.ofEntries (es.take i)) →
      HoldF C e.place.frame → HoldO C e.outcome ∧ ∀ r ∈ e.reads, HoldF C r.frame)
    (helem : ∀ (Φ : Frame) (e l b : Expr) (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat),
      HasEntry es ⟨Φ, e⟩ → HoldF C Φ → e.bodyOp? = some (l, b) →
      Memo.ofEntries es ⟨Φ, l⟩ = some (.val v) → v.asList? = some ts → ts[j]? = some t →
      C.bind Φ.instance t) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → HoldF C e.place.frame :=
  fun _ e he => (placedIn_hold hroot hstep helem).all hA hall e (List.mem_of_getElem? he)

/-- Sited frames are kept by every way that `PlacedIn` reaches a place. -/
theorem placedIn_ind {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} (hS : Setup c A L)
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    PlacedInd c es (fun π => SitF c.evidence π.frame) (SitV c.evidence) :=
  placedIn_hold (AtI.mk (fun d h => site_nil (Ctx.sitesRight c) h) (by simp))
    (fun i e hi hM hP =>
      step_sit hS hM (framed_all' hS hA hall e (List.mem_of_getElem? hi)) hP (hA.2 i e hi))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Every entry of an answer each of which is of `PlacedIn` or read by a later entry is in a sited
frame. -/
theorem sit_all' {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} (hS : Setup c A L)
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → SitF c.evidence e.place.frame :=
  fun _ e he => (placedIn_ind hS hA hall).all hA hall e (List.mem_of_getElem? he)

theorem sit_all {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} (hS : Setup c A L)
    (hL : SweepLaw c (c.prog.bound A L.rows) es) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → SitF c.evidence e.place.frame :=
  sit_all' hS hL.1 hL.placedIn

end FramesSitedProof

theorem framesSited' {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    FramesSited c es := by
  intro e he d hd
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hF := FramesSitedProof.sit_all' hS hA hall i e hi
  exact FramesSitedProof.SitI.site_inv hF.instance' d hd

/-- **The frames of a swept answer are sited**: the instance of the frame of every entry is at the
site of its path. -/
theorem framesSited {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hL : SweepLaw c (c.prog.bound A L.rows) es) : FramesSited c es := by
  intro e he d hd
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hF := FramesSitedProof.sit_all hS hL i e hi
  exact FramesSitedProof.SitI.site_inv hF.instance' d hd

/-- **Theorem 7, stability** (`Stability`): under an extension of the request by keys of
members without a fallback, a place that both answers have keeps its value, and the final sources of
its violation stay among those of the new one. -/
theorem stability (c c' : Ctx) (A : Annotations) (L : Limits) (es es' : List Entry) :
    Stability c c' A L es es' := by
  intro hS hS' hL hL' hExt
  exact stability_of_sited c c' A L es es' (framesSited hS hL) hS hS' hL hL' hExt

end Lemma.Ir
