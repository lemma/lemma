module
public import Proofs.BoundCoverPlaces
public import Proofs.TypeSound.Main5

/-! The cover of the answer (`Program.bound`): what the rule of a covered place reads is covered, the
generic parts: the forcing of a thunk, the places read in order, the junctions, the keys. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

variable (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry)

/-- A place is covered when it is a place of a node of a root or the place of a size, for the
instances and the memo of the answer. -/
def Cov (π : Place) : Prop :=
  π ∈ rootPlaces c.prog A L.rows (Memo.ofEntries es) (answerInstances es) ∨
    π ∈ sizeOfPlaces c.prog (answerInstances es)

/-- A covered place in a covered frame. -/
abbrev CV (π : Place) : Prop := Cv (Cov c A L es) (Made c es) π

/-- A covered outcome. -/
abbrev OCE (o : Outcome) : Prop := OC (Cov c A L es) (Made c es) o

/-- The cover only reads the expression shapes and the application table. -/
structure CoverFacts : Prop where
  shaped : Shaped c.prog A
  agrees : c.evidence.Agrees c.prog A

/-- A memo of earlier entries of an answer. -/
structure Env (Mi : Memo) : Prop where
  setup : CoverFacts c A
  nodup : (es.map (·.place)).Nodup
  entry : ∀ π o, Mi π = some o → ∃ e ∈ es, e.place = π ∧ e.outcome = o
  size : ∀ e ∈ es, ∀ m u, e.place.expr = .sizeOf m u → Cov c A L es e.place

variable {c A L es} {Mi : Memo}

theorem Env.memo (E : Env c A L es Mi) {π : Place} {o : Outcome} (h : Mi π = some o) :
    Memo.ofEntries es π = some o := by
  obtain ⟨e, he, rfl, rfl⟩ := E.entry π o h
  exact Memo.ofEntries_of_mem E.nodup he

theorem Env.inst (E : Env c A L es Mi) {π : Place} {o : Outcome} (h : Mi π = some o) :
    π.frame.instance ∈ answerInstances es π.frame.instance.definition := by
  obtain ⟨e, he, rfl, -⟩ := E.entry π o h
  exact mem_answerInstances.mpr ⟨rfl, e, he, rfl⟩

theorem Env.sizeCov (E : Env c A L es Mi) {π : Place} {o : Outcome} (h : Mi π = some o)
    {m u : Nat} (hp : π.expr = .sizeOf m u) : Cov c A L es π := by
  obtain ⟨e, he, rfl, -⟩ := E.entry π o h
  exact E.size e he m u hp

theorem Env.shaped (E : Env c A L es Mi) : Shaped c.prog A :=
  E.setup.shaped

/-! ## Covered places and their parts -/

theorem cov_part (E : Env c A L es Mi) {Φ : Frame} {e x : Expr}
    (h : Cov c A L es ⟨Φ, e⟩) (hb : e.bodyOp? = none) (hx : x ∈ e.parts) :
    Cov c A L es ⟨Φ, x⟩ := by
  rcases h with h | h
  · exact Or.inl (rootPlaces_part E.shaped h hb hx)
  · obtain ⟨d, D, j, t, r, -, -, -, -, hπ⟩ := mem_sizeOfPlaces.mp h
    simp only [Place.mk.injEq] at hπ
    rw [hπ.2] at hx
    simp [Expr.parts] at hx

theorem cv_part (E : Env c A L es Mi) {Φ : Frame} {e x : Expr}
    (h : CV c A L es ⟨Φ, e⟩) (hb : e.bodyOp? = none) (hx : x ∈ e.parts) :
    CV c A L es ⟨Φ, x⟩ :=
  ⟨cov_part E h.1 hb hx, h.2⟩

theorem cv_operand (E : Env c A L es Mi) {Φ : Frame} {e l bd : Expr}
    (h : CV c A L es ⟨Φ, e⟩) (hb : e.bodyOp? = some (l, bd)) : CV c A L es ⟨Φ, l⟩ := by
  refine ⟨?_, h.2⟩
  rcases h.1 with h1 | h1
  · exact Or.inl (rootPlaces_operand E.shaped h1 hb)
  · obtain ⟨d, D, j, t, r, -, -, -, -, hπ⟩ := mem_sizeOfPlaces.mp h1
    simp only [Place.mk.injEq] at hπ
    rw [hπ.2] at hb
    simp [Expr.bodyOp?] at hb

theorem cv_body (E : Env c A L es Mi) {Φ : Frame} {e l bd : Expr}
    (h : CV c A L es ⟨Φ, e⟩) (hb : e.bodyOp? = some (l, bd)) {v : Value} {ts : List Thunk}
    (hl : Mi ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) {j : Nat} {t : Thunk}
    (ht : ts[j]? = some t) (htc : TC (Cov c A L es) (Made c es) t) :
    CV c A L es ⟨Φ.extend e t (j + 1), bd⟩ := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with h1 | h1
    · exact Or.inl (rootPlaces_body E.shaped h1 hb (E.memo hl) hv ht)
    · obtain ⟨d, D, j, t, r, -, -, -, -, hπ⟩ := mem_sizeOfPlaces.mp h1
      simp only [Place.mk.injEq] at hπ
      rw [hπ.2] at hb
      simp [Expr.bodyOp?] at hb
  · obtain ⟨hi, hbd⟩ := h.2
    refine ⟨hi, ?_⟩
    intro b hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact htc
    · exact hbd b hb'

theorem cv_member (E : Env c A L es Mi) {j : Instance} {D : Definition} {m : MemberDecl} {l : Nat}
    {o : Outcome} (hj : IC (Cov c A L es) (Made c es) j) (hD : c.prog.definitions[j.definition]? = some D)
    (hm : D.member l = some m) (ho : Mi ⟨j.frame l, m.expr⟩ = some o) :
    CV c A L es ⟨j.frame l, m.expr⟩ :=
  ⟨Or.inl (rootPlaces_member (E.inst ho) hD hm), hj, fun b hb => by simp [Instance.frame, Frame.bound] at hb⟩

theorem cv_size (E : Env c A L es Mi) {j : Instance} {mm u : Nat} {o : Outcome}
    (hj : IC (Cov c A L es) (Made c es) j) (ho : Mi ⟨j.sizeFrame, .sizeOf mm u⟩ = some o) :
    CV c A L es ⟨j.sizeFrame, .sizeOf mm u⟩ :=
  ⟨E.sizeCov ho rfl, hj, fun b hb => by simp [Instance.sizeFrame, Frame.bound] at hb⟩

/-! ## Forcing and reading in order -/

variable (hG : ∀ π o, Mi π = some o → CV c A L es π → OCE c A L es o)

include hG in
theorem forces_cv {t : Thunk} {rs : List Place} {o : Outcome}
    (ht : TC (Cov c A L es) (Made c es) t) (h : Forces Mi t rs o) :
    (∀ r ∈ rs, CV c A L es r) ∧ OCE c A L es o := by
  cases h with
  | ready =>
    cases ht with
    | ready h => exact ⟨by simp, h⟩
  | pending hm =>
    have := ht.pending_cv
    exact ⟨by simpa using this, hG _ _ hm this⟩

include hG in
theorem gets_cv {ps : List Place} {os : List Outcome} (h : Gets Mi ps os)
    (hp : ∀ p ∈ ps, CV c A L es p) : ∀ o ∈ os, OCE c A L es o := by
  induction h with
  | nil => simp
  | cons hm _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hG _ _ hm (hp _ List.mem_cons_self)
    · exact ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) o ho

theorem gets_entry {ps : List Place} {os : List Outcome} (h : Gets Mi ps os) :
    ∀ p ∈ ps, ∃ o, Mi p = some o := by
  induction h with
  | nil => simp
  | cons hm _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, hm⟩
    · exact ih p hp

include hG in
theorem junction_cv {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction Mi b ps rs os) (hp : ∀ p ∈ ps, CV c A L es p) :
    (∀ r ∈ rs, CV c A L es r) ∧ ∀ o ∈ os, OCE c A L es o := by
  induction h with
  | nil => simp
  | hit hm hd =>
    exact ⟨by simpa using hp _ List.mem_cons_self, by simpa using hG _ _ hm (hp _ List.mem_cons_self)⟩
  | next hm hd hr ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp'))
    refine ⟨fun r hr' => ?_, fun o ho => ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hp _ List.mem_cons_self
      · exact ih1 r hr'
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact hG _ _ hm (hp _ List.mem_cons_self)
      · exact ih2 o ho

theorem junction_sub {Mi : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction Mi b ps rs os) : ∀ r ∈ rs, r ∈ ps := by
  induction h with
  | nil => simp
  | hit => simp
  | next hm hd hr ih =>
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih r hr')

include hG in
theorem chooses_cv {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr} {rs : List Place} {o : Outcome}
    (h : Chooses Mi Φ bs d rs o) (hd : CV c A L es ⟨Φ, d⟩)
    (hb : ∀ b ∈ bs, CV c A L es ⟨Φ, b.1⟩ ∧ CV c A L es ⟨Φ, b.2⟩) :
    (∀ r ∈ rs, CV c A L es r) ∧ OCE c A L es o := by
  induction h with
  | default hm => exact ⟨by simpa using hd, hG _ _ hm hd⟩
  | isTrue hc hb' =>
    have := hb _ List.mem_cons_self
    refine ⟨?_, hG _ _ hb' this.2⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact this.1
    · exact this.2
  | isFalse hc hr ih =>
    obtain ⟨ih1, ih2⟩ := ih hd (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
    refine ⟨fun r hr' => ?_, ih2⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact (hb _ List.mem_cons_self).1
    · exact ih1 r hr'
  | other hc hn =>
    have := hb _ List.mem_cons_self
    exact ⟨by simpa using this.1, hG _ _ hc this.1⟩

include hG in
theorem finds_cv {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat} {ts : List Thunk} {rs : List Place}
    {o : Outcome} (h : Finds c Mi op Φ cond k ts rs o)
    (hts : ∀ t ∈ ts, TC (Cov c A L es) (Made c es) t)
    (hpos : ∀ i t, ts[i]? = some t → CV c A L es ⟨Φ.extend op t (k + i), cond⟩) :
    (∀ r ∈ rs, CV c A L es r) ∧ OCE c A L es o := by
  induction h with
  | nil => exact ⟨by simp, OC.raise _ _ _⟩
  | isTrue hc hf =>
    rename_i t rest rt o
    have h0 := hpos 0 t (by simp)
    obtain ⟨f1, f2⟩ := forces_cv hG (hts t List.mem_cons_self) hf
    refine ⟨fun r hr => ?_, f2⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · simpa using h0
    · exact f1 r hr
  | isFalse hc hr ih =>
    rename_i t rest rs o
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
      (fun i t' hi => by
        have := hpos (i + 1) t' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
    refine ⟨fun r hr' => ?_, ih2⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · simpa using hpos 0 t (by simp)
    · exact ih1 r hr'
  | other hc hn =>
    rename_i t rest o
    have h0 := hpos 0 t (by simp)
    simp only [Nat.add_zero] at h0
    exact ⟨by simpa using h0, hG _ _ hc h0⟩

theorem elementPlaces_cv {op : Expr} {Φ : Frame} {ts : List Thunk} {e : Expr}
    (hpos : ∀ i t, ts[i]? = some t → CV c A L es ⟨Φ.extend op t (i + 1), e⟩) :
    ∀ p ∈ elementPlaces op Φ ts e, CV c A L es p := by
  intro p hp
  unfold elementPlaces at hp
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hp
  exact hpos i ts[i] (List.getElem?_eq_getElem hi)

end BoundProof

end Lemma.Ir
