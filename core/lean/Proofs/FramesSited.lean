module
public import Proofs.Stability
public import Proofs.ListKeys

/-! The instance of the frame of every place of a swept answer is at the site of its path
(`CORE.md` 7.2): the closure invariant that theorem 7 needs. It is proven as `ListKeys` proves that
no ready thunk holds a bad keyed table: a predicate on the values, the thunks, the instances and the
frames, kept by the rule of every place, and then carried to every entry that is swept or read by a
later one. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FramesSitedProof

open ListKeysProof

/-! ## The sites of paths -/

theorem site_nil {P : Program} {ev : Evidence} (hs : ev.SitesRight P) {d : Nat}
    (h : ev.site [] = some d) : d = P.root := by
  have h1 := (hs [] d).mp h
  generalize hq : ([] : Key) = q at h1
  cases h1 with
  | root => rfl
  | app _ _ => simp at hq
  | row _ _ _ _ _ _ => simp at hq

theorem site_app_inv {P : Program} {ev : Evidence} (hs : ev.SitesRight P) {p : Key} {n d' : Nat}
    (h : ev.site (p ++ [.application n]) = some d') :
    ∃ (d0 : Nat) (l : Option Nat) (args : List (Nat × Expr)), ev.site p = some d0 ∧
      ev.application d0 n = some (l, .apply d' n args) := by
  have h1 := (hs _ d').mp h
  generalize hq : p ++ [.application n] = q at h1
  cases h1 with
  | root => simp at hq
  | @app p' d0 n' f args hp ha =>
    have e1 := List.append_inj' hq (by simp)
    obtain ⟨rfl, hn⟩ := e1
    simp only [List.cons.injEq, Segment.application.injEq, and_true] at hn
    subst hn
    obtain ⟨l, hl⟩ := ha
    exact ⟨d0, l, args, (hs _ d0).mpr hp, hl⟩
  | row _ _ _ _ _ _ =>
    have h2 := congrArg List.getLast? hq
    simp at h2

theorem site_pos_none {P : Program} {ev : Evidence} (hs : ev.SitesRight P) {p : Key} {n : Nat}
    {ps : List Nat} (hps : ps ≠ []) {d' : Nat}
    (h : ev.site (p ++ [.application n] ++ ps.map Segment.position) = some d') : False := by
  have hex : ∃ (ps0 : List Nat) (x : Nat), ps = ps0 ++ [x] := by
    rcases List.eq_nil_or_concat ps with h0 | ⟨ps0, x, h0⟩
    · exact absurd h0 hps
    · exact ⟨ps0, x, by simpa using h0⟩
  obtain ⟨ps0, x, rfl⟩ := hex
  have e : p ++ [.application n] ++ (ps0 ++ [x]).map Segment.position =
      (p ++ [.application n] ++ ps0.map Segment.position) ++ [Segment.position x] := by simp
  rw [e] at h
  have h1 := (hs _ d').mp h
  generalize hq : (p ++ [.application n] ++ ps0.map Segment.position) ++ [Segment.position x] = q
    at h1
  cases h1 with
  | root => simp at hq
  | app _ _ =>
    have e1 := List.append_inj' hq (by simp)
    simp at e1
  | @row p' d0 l' f j' D m hp hD hm hg ht hj =>
    have hq' : (p ++ [.application n] ++ ps0.map Segment.position) ++ [Segment.position x] =
        (p' ++ [.label l']) ++ [Segment.position j'] := hq.trans (by simp)
    have e1 := List.append_inj' hq' (by simp)
    obtain ⟨hY, -⟩ := e1
    rcases List.eq_nil_or_concat ps0 with rfl | ⟨ps1, y, rfl⟩
    · have e2 := List.append_inj' (by simp at hY : p ++ [Segment.application n] = p' ++ [Segment.label l'])
        (by simp)
      simp at e2
    · have e3 : p ++ [Segment.application n] ++ (ps1.concat y).map Segment.position =
          (p ++ [Segment.application n] ++ ps1.map Segment.position) ++ [Segment.position y] := by simp
      rw [e3] at hY
      have e2 := List.append_inj' hY (by simp)
      simp at e2

theorem site_row_inv {P : Program} {ev : Evidence} (hs : ev.SitesRight P) {p : Key} {l j d' : Nat}
    (h : ev.site (p ++ [.label l, .position j]) = some d') :
    ∃ (d0 : Nat) (D : Definition) (m : MemberDecl), ev.site p = some d0 ∧
      P.definitions[d0]? = some D ∧ D.member l = some m ∧
      (m.ty = .list (.inst {d'}) ∨ m.ty = .list (.row d')) := by
  have h1 := (hs _ d').mp h
  generalize hq : p ++ [.label l, .position j] = q at h1
  cases h1 with
  | root => simp at hq
  | app _ _ =>
    have h2 := congrArg List.getLast? hq
    simp at h2
  | @row p' d0 l' f j' D m hp hD hm hg ht hj =>
    have e1 := List.append_inj' hq (by simp)
    obtain ⟨rfl, hn⟩ := e1
    simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at hn
    obtain ⟨rfl, -⟩ := hn
    exact ⟨d0, D, m, (hs _ d0).mpr hp, hD, hm, ht⟩


mutual

/-- A value is sited when every instance in it, through ranges, lists, keyed tables and the frames
of pending thunks, is at the site of its path. -/
inductive SitV (ev : Evidence) : Value → Prop where
  | bool (b : Bool) : SitV ev (.bool b)
  | num (q : ℚ) : SitV ev (.num q)
  | amt (q : ℚ) (m : Meas) : SitV ev (.amt q m)
  | text (s : List Nat) : SitV ev (.text s)
  | range {lo hi : Value} : SitV ev lo → SitV ev hi → SitV ev (.range lo hi)
  | list {ts : List Thunk} : (∀ t ∈ ts, SitT ev t) → SitV ev (.list ts)
  | inst {i : Instance} : SitI ev i → SitV ev (.inst i)
  | keyed {rows : List (Instance × List Value)} : (∀ r ∈ rows, SitI ev r.1) →
      (∀ r ∈ rows, ∀ p ∈ r.2, SitV ev p) → SitV ev (.keyed rows)

inductive SitT (ev : Evidence) : Thunk → Prop where
  | ready {v : Value} : SitV ev v → SitT ev (.ready v)
  | pending {e : Expr} {Φ : Frame} : SitF ev Φ → SitT ev (.pending e Φ)

/-- An instance is sited when the evidence gives its path no other definition than its own, and its
arguments are sited. -/
inductive SitI (ev : Evidence) : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)} :
      (∀ d', ev.site p = some d' → d' = d) → (∀ a ∈ args, SitT ev a.2) → SitI ev (.mk d p args)

inductive SitF (ev : Evidence) : Frame → Prop where
  | mk {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {o : Option Nat} :
      SitI ev i → (∀ b ∈ bs, SitT ev b.1.1) → SitF ev (.mk i bs o)

end

variable {ev : Evidence}

/-- An outcome is clean: a violation, or a clean value. -/
def SitO (ev : Evidence) : Outcome → Prop
  | .val v => SitV ev v
  | .violation .. => True

/-- A memo is clean: a place in a clean frame has a clean outcome. -/
def SoundSit (ev : Evidence) (M : Memo) : Prop :=
  ∀ π o, M π = some o → SitF ev π.frame → SitO ev o

theorem SitF.instance' {Φ : Frame} (h : SitF ev Φ) : SitI ev Φ.instance := by
  cases h with | mk hi _ => exact hi

theorem SitF.bound {Φ : Frame} (h : SitF ev Φ) : ∀ b ∈ Φ.bound, SitT ev b.1.1 := by
  cases h with | mk _ hb => exact hb

theorem SitF.of_parts {Φ : Frame} (hi : SitI ev Φ.instance) (hb : ∀ b ∈ Φ.bound, SitT ev b.1.1) :
    SitF ev Φ := by
  cases Φ with | mk i bs o => exact SitF.mk hi hb

theorem SitF.binder {Φ : Frame} {k : Nat} {t : Thunk} (h : SitF ev Φ) (hk : Φ.binders[k]? = some t) :
    SitT ev t := by
  have hm : t ∈ Φ.binders := List.mem_of_getElem? hk
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  exact h.bound b hb

theorem SitF.extend {op : Expr} {Φ : Frame} (h : SitF ev Φ) {t : Thunk} (ht : SitT ev t) (j : Nat) :
    SitF ev (Φ.extend op t j) := by
  refine SitF.of_parts h.instance' ?_
  intro b hb
  simp only [Frame.extend, Frame.bound] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ht
  · exact h.bound b hb

theorem SitI.frame {i : Instance} (h : SitI ev i) (l : Nat) : SitF ev (i.frame l) :=
  SitF.mk h (by simp)

theorem SitI.frameOf {i : Instance} (h : SitI ev i) (l : Option Nat) : SitF ev (i.frameOf l) :=
  SitF.mk h (by simp)

theorem SitI.sizeFrame {i : Instance} (h : SitI ev i) : SitF ev i.sizeFrame :=
  SitF.mk h (by simp)

theorem SitI.argument {i : Instance} {l : Nat} {t : Thunk} (h : SitI ev i)
    (ht : i.argument l = some t) : SitT ev t := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ht
  cases h with
  | mk _ hs => exact hs a (List.mem_of_find?_eq_some ha)

theorem SitV.inst_inv {i : Instance} (h : SitV ev (.inst i)) : SitI ev i := by
  cases h with | inst hi => exact hi

theorem SitV.list_inv {ts : List Thunk} (h : SitV ev (.list ts)) : ∀ t ∈ ts, SitT ev t := by
  cases h with | list ht => exact ht

theorem SitV.asList_inv {v : Value} {ts : List Thunk} (h : SitV ev v) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, SitT ev t := by
  cases h with
  | list ht => simp only [Value.asList?, Option.some.injEq] at hv; subst hv; exact ht
  | keyed hi _ =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact SitT.ready (SitV.inst (hi r hr))
  | bool => simp [Value.asList?] at hv
  | num => simp [Value.asList?] at hv
  | amt => simp [Value.asList?] at hv
  | text => simp [Value.asList?] at hv
  | range => simp [Value.asList?] at hv
  | inst => simp [Value.asList?] at hv

theorem SitV.range_inv {lo hi : Value} (h : SitV ev (.range lo hi)) : SitV ev lo ∧ SitV ev hi := by
  cases h with | range h1 h2 => exact ⟨h1, h2⟩

theorem SitO.noValue {o : Outcome} (h : o.NoValue) : SitO ev o := by
  cases o with
  | val v => exact absurd rfl (h v)
  | violation _ _ => trivial

theorem SitO.violation (S : List Source) (h : S ≠ []) : SitO ev (.violation S h) := trivial

theorem SitO.raise (c : Ctx) (Φ : Frame) (r : Requirement) : SitO ev (c.raise Φ r) := trivial

theorem SitO.of_violationOf {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    SitO ev o := by
  obtain ⟨S', h', rfl⟩ := violationOf_violation h
  trivial

theorem SitV.of_flat : ∀ v : Value, v.Flat → SitV ev v
  | .bool b, _ => .bool b
  | .num q, _ => .num q
  | .amt q m, _ => .amt q m
  | .text s, _ => .text s
  | .range lo hi, h => .range (SitV.of_flat lo h.1) (SitV.of_flat hi h.2)
  | .list _, h => absurd h (by simp [Value.Flat])
  | .inst _, h => absurd h (by simp [Value.Flat])
  | .keyed _, h => absurd h (by simp [Value.Flat])

theorem places_sit {Φ : Frame} (hF : SitF ev Φ) (es : List Expr) :
    ∀ r ∈ es.map (fun e => (⟨Φ, e⟩ : Place)), SitF ev r.frame := by
  intro r hr
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
  exact hF

theorem places_sit_f {α : Type} {Φ : Frame} (hF : SitF ev Φ) (es : List α) (f : α → Expr) :
    ∀ r ∈ es.map (fun x => (⟨Φ, f x⟩ : Place)), SitF ev r.frame := by
  intro r hr
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
  exact hF
theorem forces_sit {M : Memo} (hM : SoundSit ev M) {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) (ht : SitT ev t) : SitO ev o ∧ ∀ r ∈ rs, SitF ev r.frame := by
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

theorem gets_sit {M : Memo} (hM : SoundSit ev M) {ps : List Place} {os : List Outcome}
    (h : Gets M ps os) (hp : ∀ p ∈ ps, SitF ev p.frame) : ∀ o ∈ os, SitO ev o := by
  induction h with
  | nil => simp
  | @cons π ps o os hm hr ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hM _ _ hm (hp π (by simp))
    · exact ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) x hx

theorem getJunction_sit {M : Memo} (hM : SoundSit ev M) {b : Bool} {ps rs : List Place}
    {os : List Outcome} (h : GetJunction M b ps rs os) (hp : ∀ p ∈ ps, SitF ev p.frame) :
    (∀ r ∈ rs, SitF ev r.frame) ∧ ∀ o ∈ os, SitO ev o := by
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

theorem chooses_sit {M : Memo} (hM : SoundSit ev M) {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) (hF : SitF ev Φ) :
    SitO ev o ∧ ∀ r ∈ rs, SitF ev r.frame := by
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
  | other hc hn => exact ⟨SitO.noValue hn, by simpa using hF⟩

theorem finds_sit {c : Ctx} {M : Memo} (hM : SoundSit ev M) {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o)
    (hF : SitF ev Φ) : (∀ t ∈ ts, SitT ev t) → SitO ev o ∧ ∀ r ∈ rs, SitF ev r.frame := by
  induction h with
  | nil => exact fun _ => ⟨SitO.raise _ _ _, by simp⟩
  | isTrue hc h =>
    rename_i k t rest rt o
    intro hts
    obtain ⟨h1, h2⟩ := forces_sit hM h (hts t (by simp))
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF.extend (hts t (by simp)) k
    · exact h2 r hr
  | isFalse hc hr ih =>
    rename_i k t rest rs o
    intro hts
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
    refine ⟨ih1, ?_⟩
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hF.extend (hts t (by simp)) k
    · exact ih2 r hr'
  | other hc hn =>
    rename_i k t rest o
    intro hts
    refine ⟨SitO.noValue hn, ?_⟩
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact hF.extend (hts t (by simp)) k

theorem elementPlaces_sit {op : Expr} {Φ : Frame} (hF : SitF ev Φ) {ts : List Thunk}
    (hts : ∀ t ∈ ts, SitT ev t) (e : Expr) : ∀ r ∈ elementPlaces op Φ ts e, SitF ev r.frame := by
  intro r hr
  unfold elementPlaces at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
  exact hF.extend (hts _ (List.getElem_mem hi)) _

theorem instanceAt_sit {c : Ctx} {M : Memo} (hM : SoundSit ev M)
    (hroot : ∀ d, ev.site [] = some d → d = c.prog.root) {q : Key} {i : Instance}
    {rs : List Place} (h : InstanceAt c M q i rs) : SitI ev i ∧ ∀ r ∈ rs, SitF ev r.frame := by
  induction h with
  | root hq => exact ⟨SitI.mk (fun d hd => hroot d hd) (by simp), by simp⟩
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

theorem instancesAt_sit {c : Ctx} {M : Memo} (hM : SoundSit ev M)
    (hroot : ∀ d, ev.site [] = some d → d = c.prog.root) {ks : List Key}
    {js : List Instance} {rs : List Place} (h : InstancesAt c M ks js rs) :
    (∀ j ∈ js, SitI ev j) ∧ ∀ r ∈ rs, SitF ev r.frame := by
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

theorem pathRead_sit {c : Ctx} {M : Memo} (hM : SoundSit ev M)
    (hroot : ∀ d, ev.site [] = some d → d = c.prog.root) {q : Key} {o : Outcome}
    {rs : List Place} (h : PathRead c M q o rs) : ∀ r ∈ rs, SitF ev r.frame := by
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

theorem pathsRead_sit {c : Ctx} {M : Memo} (hM : SoundSit ev M)
    (hroot : ∀ d, ev.site [] = some d → d = c.prog.root) {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsRead c M ks os rs) : ∀ r ∈ rs, SitF ev r.frame := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact pathRead_sit hM hroot hp r hr
    · exact ih r hr

theorem pathsReadW_sit {c : Ctx} {M : Memo} (hM : SoundSit ev M)
    (hroot : ∀ d, ev.site [] = some d → d = c.prog.root) {w : Outcome} {ks : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsReadW c M w ks os rs) (hw : SitO ev w) :
    (∀ r ∈ rs, SitF ev r.frame) ∧ ∀ o ∈ os, SitO ev o := by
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
        | inst hi _ => exact SitV.inst (instanceAt_sit hM hroot hi).1
        | missing => exact SitO.raise _ _ _
      · exact ih2 o ho
  | wrong hw' _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨ih1, ?_⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hw
    · exact ih2 o ho

theorem sizePlaces_sit {names : List (Nat × Nat)} {os : List Outcome}
    (hos : ∀ x ∈ os, SitO ev x) : ∀ p ∈ sizePlaces names os, SitF ev p.frame := by
  intro p hp
  obtain ⟨m, u, j, hj, rfl⟩ := sizePlaces_mem hp
  exact (hos _ hj).inst_inv.sizeFrame

theorem sizeOut_sit {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome}
    (h : sizeOut c Φ m u oe = some o) (hoe : SitO ev oe) : SitO ev o := by
  cases oe with
  | violation S hS => simp only [sizeOut, Option.some.injEq] at h; subst h; exact hoe
  | val v =>
    simp only [sizeOut] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact SitO.raise _ _ _
      · simp only [Option.some.injEq] at h; subst h; exact hoe
    · simp at h

/-! ## What the functions of the rules give -/

theorem strict_sit {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) (hos : ∀ x ∈ os, SitO ev x)
    (hf : ∀ vs, (∀ v ∈ vs, SitV ev v) → f vs = some o → SitO ev o) : SitO ev o := by
  rcases strict_cases h with ⟨S, h', rfl⟩ | ⟨vs, hm, hfv⟩
  · trivial
  · exact hf vs (fun v hv => hos _ ((mapM_value hm).2 v hv)) hfv

theorem needed_sit {os : List Outcome} {o : Outcome} (h : Outcome.needed os = some o) :
    SitO ev o := SitO.of_violationOf h

theorem junction_sit {b : Bool} {os : List Outcome} {o : Outcome}
    (h : junction b os = some o) : SitO ev o := by
  unfold junction at h
  split_ifs at h with h1 h2
  · cases h; exact SitV.bool _
  · cases h; exact SitV.bool _
  · exact SitO.of_violationOf h

theorem primOut_sit {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {o : Outcome}
    (h : primOut c Φ op vs = some o) : SitO ev o := by
  unfold primOut at h
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v =>
    subst hro
    exact SitV.of_flat v (primitiveFlat_flat _ _ _ _ hr)
  | error cause =>
    subst hro
    exact SitO.raise _ _ _

theorem rangeOut_sit {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, SitV ev v)
    (h : rangeOut vs = some o) : SitO ev o := by
  match vs, h with
  | [a, b], h =>
    simp only [rangeOut, Option.some.injEq] at h
    subst h
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    show SitV ev _
    unfold orderedRange
    split
    · exact SitV.range hb ha
    · exact SitV.range ha hb

theorem endOut_sit {u : Bool} {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, SitV ev v)
    (h : endOut u vs = some o) : SitO ev o := by
  match vs, h with
  | [.range lo hi], h =>
    simp only [endOut, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := (hs (.range lo hi) (by simp)).range_inv
    show SitV ev _
    cases u
    · exact h1
    · exact h2

theorem withinOut_sit {vs : List Value} {o : Outcome} (h : withinOut vs = some o) : SitO ev o := by
  unfold withinOut at h
  split at h
  · split at h
    · cases h; exact SitV.bool _
    · simp at h
  · simp at h

theorem appendOut_sit {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, SitV ev v)
    (h : appendOut vs = some o) : SitO ev o := by
  match vs, h with
  | [a, b], h =>
    simp only [appendOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have ha := (hs a (by simp)).asList_inv hx
    have hb := (hs b (by simp)).asList_inv hy
    refine SitV.list ?_
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ha t ht
    · exact hb t ht

theorem topOut_sit {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, SitV ev v) (h : topOut c Φ vs = some o) : SitO ev o := by
  match vs, h with
  | [l, .num q], h =>
    simp only [topOut, Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, h⟩ := h
    split_ifs at h
    · cases h
      have := (hs l (by simp)).asList_inv hts
      exact SitV.list (fun t ht => this t (List.mem_of_mem_take ht))
    · cases h
      exact SitO.raise _ _ _

theorem foldOut_sit {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} :
    ∀ {acc : Value} {o : Outcome}, SitV ev acc → foldOut c Φ op acc vs = some o → SitO ev o := by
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
      | ok r' => exact ih (SitV.of_flat r' (primitiveFlat_flat _ _ _ _ hap)) h
      | error cause => simp only [Option.some.injEq] at h; subst h; exact SitO.raise _ _ _

theorem sumOut_sit {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {o : Outcome}
    (h : sumOut c Φ ty vs = some o) : SitO ev o := by
  unfold sumOut at h
  obtain ⟨z, hz, hf⟩ := Option.bind_eq_some_iff.mp h
  refine foldOut_sit ?_ hf
  unfold zeroOf at hz
  split at hz
  all_goals first
    | (cases hz; first | exact SitV.num _ | exact SitV.amt _ _)
    | simp at hz

theorem productOut_sit {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, SitV ev v) (h : productOut c Φ vs = some o) : SitO ev o := by
  match vs, h with
  | [], h => simp only [productOut, Option.some.injEq] at h; subst h; exact SitO.raise _ _ _
  | v :: vs, h => exact foldOut_sit (hs v (by simp)) h

theorem unitOut_sit {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : unitOut c Φ names exps dim vs = some o) : SitO ev o := by
  unfold unitOut at h
  obtain ⟨qs, hq, hro⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hro
    exact absurd hro (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hro
  cases hp : unitProduct 1 (qs.zip exps) with
  | error cause => rw [hp] at hro; cases hro; exact SitO.raise _ _ _
  | ok p => rw [hp] at hro; cases hro; exact SitV.amt _ _

theorem suppliedOut_sit {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : suppliedOut c Φ names n exps dim vs = some o) : SitO ev o := by
  unfold suppliedOut at h
  obtain ⟨qs, hq, hro⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hro
    exact absurd hro (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hro
  cases hp : suppliedProduct n (qs.zip exps) with
  | error cause => rw [hp] at hro; cases hro; exact SitO.raise _ _ _
  | ok p => rw [hp] at hro; cases hro; exact SitV.amt _ _

theorem ratioOut_sit {c : Ctx} {Φ : Frame} {n : ℚ} {u : RatioUnit} {o : Outcome}
    (ho : (primOut c Φ .mul [.num n, .num u.size]).map (fun r => match r with
      | .val (.num q) => .val (.amt q .ratio) | other => other) = some o) : SitO ev o := by
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp ho
  have h := primOut_sit (ev := ev) hr
  subst hro
  cases r with
  | val v => cases v <;> first | exact SitV.amt _ _ | exact h
  | violation _ _ => exact h
theorem SitV.keyed_inv {rows : List (Instance × List Value)} (h : SitV ev (.keyed rows)) :
    (∀ r ∈ rows, SitI ev r.1) ∧ ∀ r ∈ rows, ∀ p ∈ r.2, SitV ev p := by
  cases h with | keyed h1 h2 => exact ⟨h1, h2⟩

theorem parseRows_sit {P : Program} (fuel : Nat) :
    ∀ (vs : List Value) (rows : List (Instance × List Value)), (∀ v ∈ vs, SitV ev v) →
    P.parseRows fuel vs = some rows → ∀ r ∈ rows, SitI ev r.1 ∧ ∀ p ∈ r.2, SitV ev p := by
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
        split at h
        · simp at h
        · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨(hs _ (by simp)).inst_inv, fun p hp =>
              hs p (List.mem_cons_of_mem _ (List.mem_of_mem_take hp))⟩
          · exact ih _ rest (fun v hv => hs v (List.mem_cons_of_mem _ (List.mem_of_mem_drop hv)))
              hrest r hr
      | _ => simp [Program.parseRows] at h

theorem keyedOut_sit {c : Ctx} {Φ : Frame} {idx : Bool} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, SitV ev v) (h : keyedOut c Φ idx vs = some o) : SitO ev o := by
  unfold keyedOut at h
  obtain ⟨rows, hp, hr⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows ≠ [] ∨ idx = true ∧ ¬ Distinct rows
  · simp only [h1, ↓reduceIte] at hr
    exact SitO.of_violationOf hr
  · simp only [h1, ↓reduceIte] at hr
    by_cases h3 : Distinct rows
    · simp only [h3, ↓reduceIte] at hr
      cases idx with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        exact SitV.bool _
      | true =>
        simp only [↓reduceIte, Option.some.injEq] at hr
        subst hr
        have hc := parseRows_sit _ vs rows hs hp
        exact SitV.keyed (fun r hr => (hc r hr).1) (fun r hr => (hc r hr).2)
    · simp only [h3, ↓reduceIte, Option.some.injEq] at hr
      subst hr
      exact SitV.bool _

theorem lookupOut_sit {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, SitV ev v) (h : lookupOut c Φ vs = some o) : SitO ev o := by
  match vs, h with
  | .keyed rows :: vs, h =>
    simp only [lookupOut] at h
    obtain ⟨ks', hks, hif⟩ := Option.map_eq_some_iff.mp h
    split at hif
    · rename_i hex
      subst hif
      obtain ⟨key, hmem, hfa⟩ := hex.choose_spec
      exact SitV.inst ((hs _ (by simp)).keyed_inv.1 _ hmem)
    · subst hif
      exact SitO.raise _ _ _

theorem keyPlaces_sit {P : Program} {j : Instance} {ps : List Place} (hj : SitI ev j)
    (h : keyPlaces P j = some ps) : ∀ p ∈ ps, SitF ev p.frame := by
  intro p hp
  unfold keyPlaces at h
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, hr⟩ := FRFoldKeyed.mapM_mem hm p hp
  obtain ⟨m, hm', rfl⟩ := Option.map_eq_some_iff.mp hr
  exact hj.frame l

theorem keys_sit {c : Ctx} {M : Memo} (hM : SoundSit ev M) {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) :
    (∀ t ∈ ts, SitT ev t) → (∀ r ∈ rs, SitF ev r.frame) ∧ ∀ o ∈ os, SitO ev o := by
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

theorem readsSup_sit {c : Ctx} {M : Memo} (hM : SoundSit ev M)
    (hroot : ∀ d, ev.site [] = some d → d = c.prog.root) {Φ : Frame} {i : Instance} {l : Nat}
    {T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (hrow : ∀ dd, (T = .list (.inst {dd}) ∨ T = .list (.row dd)) → ∀ (j d' : Nat),
      ev.site (i.path ++ [.label l, .position j]) = some d' → d' = dd)
    (h : ReadsSup c M Φ i l Tm T rv rs o) :
    SitO ev o ∧ ∀ r ∈ rs, SitF ev r.frame := by
  cases h with
  | wrong _ => exact ⟨SitO.raise _ _ _, by simp⟩
  | bool => exact ⟨SitV.bool _, by simp⟩
  | num _ => exact ⟨SitV.num _, by simp⟩
  | text _ => exact ⟨SitV.text _, by simp⟩
  | amount hs hj hg ho =>
    obtain ⟨hrj, hoj⟩ := pathsReadW_sit hM hroot hj (SitO.raise _ _ _)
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
    refine SitV.list ?_
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact SitT.ready (hvs v hv)
  | rowsInst hS =>
    subst hS
    refine ⟨SitV.list ?_, by simp⟩
    intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact SitT.ready (SitV.inst (SitI.mk (fun d' hd' => hrow _ (Or.inl rfl) (j + 1) d' hd')
      (by simp)))
  | rowsRow =>
    refine ⟨SitV.list ?_, by simp⟩
    intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact SitT.ready (SitV.inst (SitI.mk (fun d' hd' => hrow _ (Or.inr rfl) (j + 1) d' hd')
      (by simp)))

theorem readsItems_sit {c : Ctx} {M : Memo} (hM : SoundSit ev M)
    (hroot : ∀ d, ev.site [] = some d → d = c.prog.root) {Φ : Frame} {i : Instance} {l : Nat}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) :
    (∀ o ∈ os, SitO ev o) ∧ ∀ r ∈ rs, SitF ev r.frame := by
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
theorem mapM_inst_sit {os : List Outcome} {js : List Instance} (hos : ∀ x ∈ os, SitO ev x)
    (hj : os.mapM Outcome.inst? = some js) : ∀ j ∈ js, SitI ev j := by
  intro j hj'
  obtain ⟨x, hx, hxj⟩ := FRFoldKeyed.mapM_mem hj j hj'
  cases x with
  | val v =>
    cases v <;> simp [Outcome.inst?] at hxj
    subst hxj
    exact (hos _ hx).inst_inv
  | violation _ _ => simp [Outcome.inst?] at hxj

theorem SitI.site_inv {i : Instance} (h : SitI ev i) :
    ∀ d, ev.site i.path = some d → d = i.definition := by
  cases h with
  | mk hs _ => exact hs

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
    (bd, ab, al.total, true) ∈ Expr.children F b a e := by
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
    exact ⟨D, hD, r, hr, al.total, true, this, fun h => absurd h (by simp)⟩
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

/-- The instance that an application makes is at the site of its path (7.2, 7.9). -/
theorem apply_sited {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {f n : Nat} {args : List (Nat × Expr)} (hFr : Framed c A ⟨Φ, .apply f n args⟩)
    (hF : SitF c.evidence Φ) :
    ∀ d', c.evidence.site
      (Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position) = some d' →
      d' = f := by
  intro d' hsite
  by_cases hpos : Φ.positions = []
  · rw [hpos, List.map_nil, List.append_nil] at hsite
    obtain ⟨d0, l, args', hs0, hap⟩ := site_app_inv hS.sites hsite
    have hd0 : d0 = Φ.instance.definition := hF.instance'.site_inv d0 hs0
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
  · exact (site_pos_none hS.sites hpos hsite).elim

/-- The rule of a place in a sited frame, read in a sited memo, gives a sited outcome and reads
places in sited frames. -/
theorem step_sit {c : Ctx} {A : Annotations} {L : Limits} {M : Memo} (hS : Setup c A L)
    (hM : SoundSit c.evidence M) {π : Place} {rs : List Place} {o : Outcome}
    (hFr : FramedG c A π) (hF : SitF c.evidence π.frame) (h : Step c M π rs o) :
    SitO c.evidence o ∧ ∀ r ∈ rs, SitF c.evidence r.frame := by
  have hroot : ∀ d, c.evidence.site [] = some d → d = c.prog.root := fun d h => site_nil hS.sites h
  obtain ⟨Φ, e⟩ := π
  change SitF c.evidence Φ at hF
  cases h with
  | boolean => exact ⟨SitV.bool _, by simp⟩
  | number => exact ⟨SitV.num _, by simp⟩
  | text => exact ⟨SitV.text _, by simp⟩
  | self => exact ⟨SitV.inst hF.instance', by simp⟩
  | member hD hm h =>
    exact ⟨hM _ _ h (hF.instance'.frame _), by simpa using hF.instance'.frame _⟩
  | binder ht h => exact forces_sit hM h (hF.binder ht)
  | project he hD hm h =>
    have hj := (hM _ _ he hF).inst_inv
    refine ⟨hM _ _ h (hj.frame _), ?_⟩
    simp [hF, hj.frame _]
  | projectNone he hn => exact ⟨SitO.noValue hn, by simpa using hF⟩
  | @apply _ f n args =>
    have hFr' : Framed c A ⟨Φ, .apply f n args⟩ := by
      rcases hFr with h | ⟨m, u, j, hp, _⟩
      · exact h
      · cases hp
    refine ⟨SitV.inst (SitI.mk (apply_sited hS hFr' hF) ?_), by simp⟩
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact SitT.pending hF
  | givenBound hb h => exact forces_sit hM h (hF.instance'.argument hb)
  | givenSupplied hb hD hm hr h =>
    refine readsSup_sit hM hroot ?_ h
    intro dd hT j d' hsite
    obtain ⟨d0, D0, m0, hd0, hD0, hm0, ht0⟩ := site_row_inv hS.sites hsite
    have hdef : d0 = Φ.instance.definition := by
      have := hF.instance'.site_inv d0 hd0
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
  | givenFallback hb hr h => exact ⟨hM _ _ h hF, by simpa using hF⟩
  | givenPresent hb hr => exact ⟨SitO.raise _ _ _, by simp⟩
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
  | within h ho =>
    exact ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => withinOut_sit hf), by simp [hF]⟩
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
    exact SitO.raise _ _ _
  | list =>
    refine ⟨SitV.list ?_, by simp⟩
    intro t ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
    exact SitT.pending hF
  | append h ho =>
    exact ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => appendOut_sit hvs hf), by simp [hF]⟩
  | map hl hva =>
    have hts := (hM _ _ hl hF).asList_inv hva
    refine ⟨SitV.list ?_, by simp [hF]⟩
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
    exact SitT.pending (hF.extend (hts _ (List.getElem_mem hi)) _)
  | mapNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
  | filter hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_sit (op := op) hF hts
    refine ⟨strict_sit ho (gets_sit hM h (hep _ _)) ?_, ?_⟩
    · intro vs _ hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact SitV.list (fun t ht => hts t (keep_sub t ht))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact hep _ _ r hr
  | filterNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
  | sort hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_sit (op := op) hF hts
    refine ⟨strict_sit ho (gets_sit hM h (hep _ _)) ?_, ?_⟩
    · intro vs _ hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact SitV.list (fun t ht => hts t (sortThunks_sub t ht))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact hep _ _ r hr
  | sortNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
  | find hl hva h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := finds_sit hM h hF hts
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | findNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
  | any hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, -⟩ := getJunction_sit hM h (elementPlaces_sit hF hts _)
    refine ⟨junction_sit ho, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | anyNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
  | all hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, -⟩ := getJunction_sit hM h (elementPlaces_sit hF hts _)
    refine ⟨junction_sit ho, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | allNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
  | sum hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_sit (op := op) hF hts
    refine ⟨strict_sit ho (gets_sit hM h (hep _ _)) (fun vs _ hf => sumOut_sit hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hep _ _ r hr
  | sumNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
  | product hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_sit (op := op) hF hts
    refine ⟨strict_sit ho (gets_sit hM h (hep _ _))
      (fun vs hvs hf => productOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hep _ _ r hr
  | productNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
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
  | firstEmpty hl _ => exact ⟨SitO.raise _ _ _, by simp [hF]⟩
  | firstNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
  | last hl hva ht h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := forces_sit hM h (hts _ (List.mem_of_getLast? ht))
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | lastEmpty hl _ => exact ⟨SitO.raise _ _ _, by simp [hF]⟩
  | lastNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
  | unique hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := keys_sit hM h hts
    refine ⟨strict_sit ho h2 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | uniqueNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
  | index hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := keys_sit hM h hts
    refine ⟨strict_sit ho h2 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | indexNone hl hn => exact ⟨SitO.noValue hn, by simp [hF]⟩
  | lookup h ho =>
    exact ⟨strict_sit ho (gets_sit hM h (places_sit hF (_ :: _)))
      (fun vs hvs hf => lookupOut_sit hvs hf), places_sit hF (_ :: _)⟩

/-! ## Every entry of a reachable answer is in a clean frame -/

theorem soundSit_take {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hL : SweepLaw c (c.prog.bound A L.rows) es) :
    ∀ i, SoundSit c.evidence (Memo.ofEntries (es.take i)) := by
  have hA := hL.1
  intro i
  induction i with
  | zero =>
    intro π o h
    simp [Memo.ofEntries] at h
  | succ i ih =>
    by_cases hi : i < es.length
    · have he : es[i]? = some es[i] := by simp [hi]
      have hstep := hA.2 i es[i] he
      have hfr := framed_all hS hL es[i] (List.getElem_mem hi)
      rw [List.take_add_one, he]
      intro π o hπ hF
      simp only [Option.toList_some] at hπ
      rcases Memo.ofEntries_snoc hπ with h1 | ⟨h1, h2⟩
      · exact ih π o h1 hF
      · subst h1
        subst h2
        exact (step_sit hS ih hfr hF hstep).1
    · have h1 : es.length ≤ i := by omega
      rw [List.take_of_length_le h1] at ih
      rw [List.take_of_length_le (by omega)]
      exact ih

theorem root_sit {c : Ctx} (hroot : ∀ d, ev.site [] = some d → d = c.prog.root) {π : Place}
    (h : c.RootPlace π) : SitF ev π.frame := by
  obtain ⟨D, m, hD, hm, rfl⟩ := h
  exact (SitI.mk (fun d hd => hroot d hd) (by simp) : SitI ev c.rootInstance).frame _

theorem SitT.frame_of_eq {t : Thunk} {e : Expr} {Φ : Frame} (h : SitT ev t)
    (he : t = .pending e Φ) : SitF ev Φ := by
  subst he
  cases h with
  | pending hf => exact hf

theorem SitT.value_of_eq {t : Thunk} {v : Value} (h : SitT ev t) (he : t = .ready v) :
    SitV ev v := by
  subst he
  cases h with
  | ready hv => exact hv

theorem SitV.inst_of_eq {v : Value} {j : Instance} (h : SitV ev v) (hj : v = .inst j) :
    SitI ev j := by
  subst hj
  exact h.inst_inv

mutual

theorem swept_sit {c : Ctx} {M : Memo} (hM : SoundSit ev M)
    (hroot : ∀ d, ev.site [] = some d → d = c.prog.root) {π : Place} (h : Swept c M π) :
    SitF ev π.frame :=
  match π, h with
  | _, .root hr => root_sit hroot hr
  | _, .list hπ hv ht he =>
    ((hM _ _ hv (swept_sit hM hroot hπ)).list_inv _ ht).frame_of_eq he
  | _, .inst _ hv hj _ _ => ((sweptValue_sit hM hroot hv).inst_of_eq hj).frame _

theorem sweptValue_sit {c : Ctx} {M : Memo} (hM : SoundSit ev M)
    (hroot : ∀ d, ev.site [] = some d → d = c.prog.root) {v : Value}
    (h : SweptValue c M v) : SitV ev v :=
  match v, h with
  | _, .place hπ hv => hM _ _ hv (swept_sit hM hroot hπ)
  | _, .ready hl ht hr => ((sweptValue_sit hM hroot hl).list_inv _ ht).value_of_eq hr
  | _, .row hk hr => SitV.inst ((sweptValue_sit hM hroot hk).keyed_inv.1 _ hr)

end

/-- Every entry of an answer for the swept places is in a sited frame. -/
theorem sit_all {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} (hS : Setup c A L)
    (hL : SweepLaw c (c.prog.bound A L.rows) es) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → SitF c.evidence e.place.frame := by
  have hA := hL.1
  have hroot : ∀ d, c.evidence.site [] = some d → d = c.prog.root := fun d h => site_nil hS.sites h
  have hfull : SoundSit c.evidence (Memo.ofEntries es) := by
    have := soundSit_take hS hL es.length
    rwa [List.take_length] at this
  have key : ∀ k i e, es.length - i ≤ k → es[i]? = some e → SitF c.evidence e.place.frame := by
    intro k
    induction k with
    | zero =>
      intro i e hk he
      have := (List.getElem?_eq_some_iff.mp he).1
      omega
    | succ k ih =>
      intro i e hk he
      rcases hL.2.2.2 i e he with hsw | ⟨j, e1, e2, hij, h1, h2, hr⟩
      · exact swept_sit hfull hroot hsw
      · have h1' : e1 = e := by rw [he] at h1; exact (Option.some.inj h1).symm
        subst h1'
        have hf2 := ih j e2 (by
          have := (List.getElem?_eq_some_iff.mp h2).1
          omega) h2
        exact (step_sit hS (soundSit_take hS hL j) (framed_all hS hL e2 (List.mem_of_getElem? h2))
          hf2 (hA.2 j e2 h2)).2 _ hr
  intro i e he
  exact key es.length i e (Nat.sub_le _ _) he

end FramesSitedProof

/-- **The frames of a swept answer are sited**: the instance of the frame of every entry is at the
site of its path (7.2). -/
theorem framesSited {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hL : SweepLaw c (c.prog.bound A L.rows) es) : FramesSited c es := by
  intro e he d hd
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hF := FramesSitedProof.sit_all hS hL i e hi
  exact hF.instance'.site_inv d hd

/-- **Theorem 7, stability** (`CORE.md` 7.2, 12): under an extension of the request by keys of
members without a fallback, a place that both answers have keeps its value, and the final sources of
its violation stay among those of the new one. -/
theorem stability (c c' : Ctx) (A : Annotations) (L : Limits) (es es' : List Entry) :
    Stability c c' A L es es' := by
  intro hS hS' hL hL' hExt
  exact stability_of_sited c c' A L es es' (framesSited hS hL) hS hS' hL hL' hExt

end Lemma.Ir
