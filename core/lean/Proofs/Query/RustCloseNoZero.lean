module
public import Proofs.QueryDemandReached
public import Proofs.QueryDemandRunLoop
public import Proofs.QueryDemandRegionRen
public import Proofs.QueryWorldTSStepGiven
public import Proofs.QueryStepFacts
public import Proofs.QueryFamilyBase
public import Proofs.Query.RustWorldGlobalMemo

/-! Part C10a of goal 5, run 4: **no position `0` below the root of a node** (the panic of
`visit_given`, `has_zero(rel)`, and `ClosedCore.noZero`), from the plan (`Scoped`, third clause:
an application in a body is closed below, `Program.ClosedBelow`).

A position `0` on the path of an instance that follows no label (`LooseZ`) is a position of a frame
at the unknown element after an application. The check `NoZ` says: an instance with such a path is
of a definition that is sealed (`Program.Sealed`) and binds every member with a `given`. The world
keeps it (`worldCheck_noZ`): an application in a body is closed below, and an application in a
sealed definition is closed and of a sealed definition; a row is never made below such a path, as
the `given` of its list is bound; a root is never at such a path (no key of a request, and none that
a request may supply, has such a position). The frame of every entry of an answer satisfies it
(`entry_noZ`), and canonicalizing keeps it (`loop_noZ`). So a `given` that no argument binds, in a
frame that satisfies it, has no position `0` on its path but the roots (`given_noLoose`), and none
below its innermost root (`given_noZero`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Positions that follow no label -/

/-- The part before the index `i` of the key is a label. -/
def LabelBefore (p : Key) (i : Nat) : Prop := ∃ k l, i = k + 1 ∧ p[k]? = some (.label l)

/-- The key has a position `0` that follows no label: a position of a frame after an
application, at the unknown element. -/
def LooseZ (p : Key) : Prop := ∃ i, p[i]? = some (.position 0) ∧ ¬ LabelBefore p i

/-- Every position of the key follows a label (the keys of the sites). -/
def PosLabeled (p : Key) : Prop := ∀ i j, p[i]? = some (.position j) → LabelBefore p i

theorem labelBefore_append_left {p x : Key} {i : Nat} (hi : i ≤ p.length) :
    LabelBefore (p ++ x) i ↔ LabelBefore p i := by
  constructor
  · rintro ⟨k, l, rfl, hk⟩
    exact ⟨k, l, rfl, by rwa [List.getElem?_append_left (by omega)] at hk⟩
  · rintro ⟨k, l, rfl, hk⟩
    exact ⟨k, l, rfl, by rw [List.getElem?_append_left (by omega)]; exact hk⟩

theorem looseZ_append_left {p : Key} (h : LooseZ p) (x : Key) : LooseZ (p ++ x) := by
  obtain ⟨i, hi, hn⟩ := h
  have hlt : i < p.length := (List.getElem?_eq_some_iff.mp hi).1
  exact ⟨i, by rw [List.getElem?_append_left hlt]; exact hi,
    fun h => hn ((labelBefore_append_left hlt.le).mp h)⟩

/-- A loose position of an extension `p ++ x` is in `p`, or in `x` at `t`. -/
theorem looseZ_append {p x : Key} (h : LooseZ (p ++ x)) :
    LooseZ p ∨ ∃ t, x[t]? = some (.position 0) ∧ ¬ LabelBefore (p ++ x) (p.length + t) := by
  obtain ⟨i, hi, hn⟩ := h
  by_cases hlt : i < p.length
  · left
    exact ⟨i, by rwa [List.getElem?_append_left hlt] at hi,
      fun h => hn ((labelBefore_append_left hlt.le).mpr h)⟩
  · right
    refine ⟨i - p.length, ?_, ?_⟩
    · rwa [List.getElem?_append_right (by omega)] at hi
    · rwa [show p.length + (i - p.length) = i by omega]

/-- An application adds a loose position only at a position of its frame. -/
theorem looseZ_app {p : Key} {n : Nat} {ps : List Nat}
    (h : LooseZ (p ++ [.application n] ++ ps.map Segment.position)) : LooseZ p ∨ ps ≠ [] := by
  by_cases hps : ps = []
  · subst hps
    left
    rw [List.map_nil, List.append_nil] at h
    rcases looseZ_append h with h | ⟨t, ht, -⟩
    · exact h
    · rcases t with _ | t <;> simp at ht
  · exact Or.inr hps

/-- A row adds no loose position. -/
theorem looseZ_row {p : Key} {l j : Nat} (h : LooseZ (p ++ [.label l, .position j])) :
    LooseZ p := by
  rcases looseZ_append h with h | ⟨t, ht, hn⟩
  · exact h
  · rcases t with _ | _ | t
    · simp at ht
    · exact (hn ⟨p.length, l, rfl, by simp⟩).elim
    · simp at ht

/-- **The keys of the sites have every position after a label.** -/
theorem site_posLabeled {P : Program} {ev : Evidence} {p : Key} {d : Nat} (h : Site P ev p d) :
    PosLabeled p := by
  induction h with
  | root => intro i j hi; simp at hi
  | @app p d n f args _ _ ih =>
    intro i j hi
    by_cases hlt : i < p.length
    · rw [List.getElem?_append_left hlt] at hi
      exact (labelBefore_append_left hlt.le).mpr (ih i j hi)
    · rw [List.getElem?_append_right (by omega)] at hi
      rcases hq : i - p.length with _ | t
      · rw [hq] at hi; simp at hi
      · rw [hq] at hi; simp at hi
  | @row p d l f j' D m _ _ _ _ _ _ ih =>
    intro i j hi
    by_cases hlt : i < p.length
    · rw [List.getElem?_append_left hlt] at hi
      exact (labelBefore_append_left hlt.le).mpr (ih i j hi)
    · rw [List.getElem?_append_right (by omega)] at hi
      rcases hq : i - p.length with _ | _ | t
      · rw [hq] at hi; simp at hi
      · exact ⟨p.length, l, by omega, by simp⟩
      · rw [hq] at hi; simp at hi

/-- A label after a key whose positions follow labels keeps it so. -/
theorem PosLabeled.label {p : Key} (h : PosLabeled p) (l : Nat) : PosLabeled (p ++ [.label l]) := by
  intro i j hi
  by_cases hlt : i < p.length
  · rw [List.getElem?_append_left hlt] at hi
    exact (labelBefore_append_left hlt.le).mpr (h i j hi)
  · rw [List.getElem?_append_right (by omega)] at hi
    rcases hq : i - p.length with _ | t
    · rw [hq] at hi; simp at hi
    · rw [hq] at hi; simp at hi

theorem forall₂_get {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {i : Nat} {a : α} (ha : xs[i]? = some a) :
    ∃ b, ys[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | @cons x y xs ys hxy _ ih =>
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨y, rfl, hxy⟩
    · simpa using ih (by simpa using ha)

theorem forall₂_get' {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {i : Nat} {b : β} (hb : ys[i]? = some b) :
    ∃ a, xs[i]? = some a ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hb
  | @cons x y xs ys hxy _ ih =>
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      exact ⟨x, rfl, hxy⟩
    · simpa using ih (by simpa using hb)

/-- A key that a loose key matches has a position that follows no label. -/
theorem matches_loose {κ k : Key} (hm : Key.Matches κ k) (h : LooseZ κ) : ¬ PosLabeled k := by
  intro hk
  obtain ⟨i, hi, hn⟩ := h
  obtain ⟨s, hs, hms⟩ := forall₂_get hm hi
  obtain ⟨j, rfl, -⟩ := hms
  obtain ⟨k', l, hk', hl⟩ := hk i j hs
  apply hn
  refine ⟨k', l, hk', ?_⟩
  obtain ⟨s', hs', hm'⟩ := forall₂_get' hm hl
  rw [hs']
  cases s' with
  | position j' =>
    cases j' with
    | zero => obtain ⟨_, h, -⟩ := hm'; cases h
    | succ j' => simp [Segment.Matches] at hm'
  | label l' => simp only [Segment.Matches] at hm'; rw [hm']
  | application n' => simp [Segment.Matches] at hm'

/-! ## The applications of a body -/

/-- `occ_flag` with both directions: an occurrence is in the body of a list operator exactly when
its scope has binders. -/
theorem occ_flag_iff {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (h : Occ P A d Γ ns e a) :
    ¬ e.IsSizeOf → ∃ D, P.definitions[d]? = some D ∧ ∃ r ∈ D.roots A d, ∃ (F : Nat) (b : Bool),
      (e, F, b, a) ∈ Expr.occ 0 r.2 r.1 ∧ (b = true ↔ ns ≠ []) := by
  have hne : ∀ {e : Expr} {p : Expr}, p ∈ e.parts → ¬ e.IsSizeOf := by
    intro e p hp hs
    cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp
  induction h with
  | @member D m hD hm =>
    intro _
    exact ⟨D, hD, (m.expr, A.member d m.label),
      Definition.mem_roots.mpr (Or.inl ⟨m, hm, rfl⟩), 0, false,
      by simp [Expr.occ, Expr.occFuel_succ], by simp⟩
  | sizeOf hD ht hr => intro hs; exact absurd trivial hs
  | @size D t r hD ht hr =>
    intro _
    exact ⟨D, hD, (r.size, A.size d t.measure r.name),
      Definition.mem_roots.mpr (Or.inr ⟨t, ht, r, hr, rfl⟩), 0, false,
      by simp [Expr.occ, Expr.occFuel_succ], by simp⟩
  | @part Γ ns e p a pa ho hp hn hg ih =>
    intro _
    obtain ⟨D, hD, r, hr, F, b, hm, hfl⟩ := ih (hne (List.of_mem_zip hp).1)
    obtain ⟨c, hc, h1, h2⟩ := Expr.children_cover (F := F) (b := b) hp
    have := Expr.mem_occ_child hm hc
    simp only at h1 h2
    rw [h1, h2] at this
    exact ⟨D, hD, r, hr, c.2.2.1, c.2.2.2, this, by rw [children_flag_none hn c hc]; exact hfl⟩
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
    exact ⟨D, hD, r, hr, al.total + F, true, this, by simp⟩
  | @fallback Γ ns l fb a pa f ho hp ih =>
    intro _
    obtain ⟨D, hD, r, hr, F, b, hm, hfl⟩ := ih (by simp [Expr.IsSizeOf])
    have hp' : (f, pa) ∈ (Expr.given l fb).parts.zip a.parts := by simpa [Expr.parts] using hp
    obtain ⟨c, hc, h1, h2⟩ := Expr.children_cover (F := F) (b := b) hp'
    have := Expr.mem_occ_child hm hc
    simp only at h1 h2
    rw [h1, h2] at this
    have hn : (Expr.given l fb).bodyOp? = none := by simp [Expr.bodyOp?]
    exact ⟨D, hD, r, hr, c.2.2.1, c.2.2.2, this, by rw [children_flag_none hn c hc]; exact hfl⟩

/-- An application that occurs in a root of a definition is an application of the program. -/
theorem mem_applications {P : Program} {A : Annotations} {d : Nat} {D : Definition}
    (hD : P.definitions[d]? = some D) {r : Expr × Ann} (hr : r ∈ D.roots A d) {f n : Nat}
    {args : List (Nat × Expr)} {F : Nat} {b : Bool} {a : Ann}
    (hm : (Expr.apply f n args, F, b, a) ∈ Expr.occ 0 r.2 r.1) :
    (d, f, args, b, a) ∈ P.applications A := by
  unfold Program.applications
  refine List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
  exact List.mem_filterMap.mpr ⟨_, List.mem_flatMap.mpr ⟨r, hr, hm⟩, rfl⟩

/-- **The application of a good place** is an application of the program in the definition of the
instance of its frame, in the body of a list operator when the frame has binders. -/
theorem good_application {π : Place} (hg : GoodP w A π) {f n : Nat}
    {args : List (Nat × Expr)} (he : π.expr = .apply f n args) :
    ∃ b a, (π.frame.instance.definition, f, args, b, a) ∈ w.ctx.prog.applications A ∧
      (π.frame.positions ≠ [] → b = true) := by
  obtain ⟨⟨r0, l0, d1, Γ, ns, ops, a, hd1, hoccR, hFT, -⟩, -⟩ := hg
  have hocc := hoccR.toOcc
  rw [he] at hocc
  obtain ⟨D, hD, r, hr, F, b, hm, hfl⟩ := occ_flag_iff hocc (by simp [Expr.IsSizeOf])
  refine ⟨b, a, ?_, fun hpos => hfl.mpr ?_⟩
  · rw [← hd1]
    exact mem_applications hD hr hm
  · cases hFT with
    | mk hw hi hd hl hn hb hz =>
      intro hns
      apply hpos
      have h0 : Γ.binders.length = 0 := by rw [← hn, hns]; rfl
      have hbound : π.frame.bound = [] := List.length_eq_zero_iff.mp (by rw [hl, h0])
      simp [Frame.positions, hbound]

/-! ## The check -/

/-- The definition of an instance and its arguments bind every member with a `given`. -/
def AllBound (P : Program) (i : Instance) : Prop :=
  ∀ D, P.definitions[i.definition]? = some D → ∀ m ∈ D.members, m.expr.IsGiven →
    (i.argument m.label).isSome

/-- **The check of the loose positions**: an instance at a path with a position `0` that follows no
label is of a sealed definition and binds every member with a `given`. -/
def NoZ (P : Program) (A : Annotations) : Check where
  inst i := LooseZ i.path → P.Sealed A i.definition ∧ AllBound P i
  bind _ _ := True

theorem argument_isSome_map {f : Nat} {p : Key} {args : List (Nat × Expr)} {g : Expr → Thunk}
    {l : Nat} (h : l ∈ args.map Prod.fst) :
    ((Instance.mk f p (args.map fun a => (a.1, g a.2))).argument l).isSome := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  simp only [Instance.argument, Instance.arguments, Option.isSome_map]
  rw [List.find?_isSome]
  exact ⟨(x.1, g x.2), List.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩

/-- An application closed and of a sealed definition makes an instance that satisfies the check. -/
theorem noZ_app {P : Program} {A : Annotations} {f : Nat} {p : Key} {args : List (Nat × Expr)}
    {g : Expr → Thunk} (hs : P.Sealed A f) (hc : P.Closed f args) :
    P.Sealed A f ∧ AllBound P (.mk f p (args.map fun a => (a.1, g a.2))) :=
  ⟨hs, fun D hD m hm hg => argument_isSome_map (hc D hD m hm hg)⟩

/-- In a sealed definition, an application is closed and of a sealed definition. -/
theorem sealed_app {P : Program} {A : Annotations} {d f : Nat} {args : List (Nat × Expr)}
    {b : Bool} {a : Ann} (hs : P.Sealed A d) (ha : (d, f, args, b, a) ∈ P.applications A) :
    P.Sealed A f ∧ P.Closed f args := by
  refine ⟨fun g hg => hs g (Relation.ReflTransGen.head ⟨_, ha, rfl, rfl⟩ hg), ?_⟩
  exact hs d Relation.ReflTransGen.refl _ ha rfl

/-- The member of a `given` at a good place is that `given`. -/
theorem good_given (E : Env w A L) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hg : GoodP w A ⟨Φ, .given l fb⟩) :
    ∃ D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ m ∈ D.members ∧
      m.label = l ∧ m.expr = .given l fb := by
  obtain ⟨d, Γ, ns, a, hP⟩ := QueryDepthW.Family.good_placeTyW hg
  obtain ⟨-, -, -, hd, D, m, hD, hm, hme, -⟩ := QueryDepthW.TS.GivenP.given_ctx E.hyp hP
  subst hd
  unfold Definition.member at hm
  exact ⟨D, m, hD, List.mem_of_find?_eq_some hm, by simpa using List.find?_some hm, hme⟩

/-- A frame whose instance satisfies the check, with a `given` at a good place that no argument
binds, is at a path with no loose position. -/
theorem given_noLoose (E : Env w A L) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hg : GoodP w A ⟨Φ, .given l fb⟩) (hI : (NoZ w.ctx.prog A).inst Φ.instance)
    (hb : Φ.instance.argument l = none) : ¬ LooseZ Φ.instance.path := by
  intro hl
  obtain ⟨D, m, hD, hm, rfl, hme⟩ := good_given E hg
  have := (hI hl).2 D hD m hm (by rw [hme]; trivial)
  rw [hb] at this
  exact absurd this (by simp)

/-- **A `given` whose list a request may supply, or does, is at a path with no loose position.** -/
theorem unsettled_noLoose (E : Env w A L) {Φ : Frame} {l : Nat} {T : Ty}
    (hs : w.Unsettled Φ l T) : ¬ LooseZ Φ.instance.path := by
  intro hl
  have hk : LooseZ (Φ.keyOf l) := looseZ_append_left hl [Segment.label l]
  rcases hs with ⟨k, hm, ho⟩ | ⟨rv, f, hr, -, -, -⟩
  · obtain ⟨p, l', d, D, m, rfl, hsite, -⟩ := E.openKey k ho
    exact matches_loose hm hk
      ((site_posLabeled (((Ctx.sitesRight w.ctx) p d).mp hsite)).label l')
  · have h0 := QuerySimGiven.no_zero_of_req ⟨_, E.hyp.setup.intake⟩ (k := Φ.keyOf l)
      (by rw [hr]; simp)
    obtain ⟨i, hi, -⟩ := hk
    exact h0 (List.mem_of_getElem? hi)

/-- **A root has no loose position.** -/
theorem isRoot_noLoose (E : Env w A L) {R : Key} {dd : Nat} (h : IsRoot w R dd) : ¬ LooseZ R := by
  obtain ⟨Φ, l, D, m, rfl, -, -, -, -, hs⟩ := h
  intro hl
  have : LooseZ (Φ.instance.path ++ [.label l, .position 0]) := by
    unfold Frame.keyOf at hl
    simpa using hl
  exact unsettled_noLoose E hs (looseZ_row this)

/-- **The instance that an application at a good place makes satisfies the check**, when the
instance of the frame does: an application in a body is closed below (`Scoped`), one in a sealed
definition is closed and of a sealed definition. -/
theorem noZ_apply (E : Env w A L) {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hg : GoodP w A ⟨Φ, .apply f n args⟩) (hI : (NoZ w.ctx.prog A).inst Φ.instance) :
    (NoZ w.ctx.prog A).inst (.mk f (Φ.instance.path ++ [.application n] ++
      Φ.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 Φ))) := by
  intro hl
  obtain ⟨b, a, ha, hb⟩ := good_application hg (π := ⟨Φ, .apply f n args⟩) rfl
  rcases looseZ_app hl with hl0 | hpos
  · obtain ⟨hs, -⟩ := hI hl0
    obtain ⟨hs', hc⟩ := sealed_app hs ha
    exact noZ_app (g := fun x => Thunk.pending x Φ) hs' hc
  · have hcb := E.scope.2.2.1 _ ha (hb hpos)
    exact noZ_app (f := f) (args := args) (g := fun x => Thunk.pending x Φ) hcb.2 hcb.1

/-- A row of a `given` at a good place that no argument binds satisfies the check, when the instance
of the frame does: the path of the frame has no loose position. -/
theorem noZ_row (E : Env w A L) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hg : GoodP w A ⟨Φ, .given l fb⟩) (hI : (NoZ w.ctx.prog A).inst Φ.instance)
    (hb : Φ.instance.argument l = none) (dd j : Nat) :
    (NoZ w.ctx.prog A).inst (.mk dd (Φ.instance.path ++ [.label l, .position j]) []) :=
  fun hl => (given_noLoose E hg hI hb (looseZ_row hl)).elim

/-- **The world keeps the check of the loose positions.** -/
theorem worldCheck_noZ (E : Env w A L) : WorldCheck w A (NoZ w.ctx.prog A) where
  root := fun ⟨i, hi, _⟩ => by simp [Instance.path] at hi
  app {Φ f n args} hg hF _ := noZ_apply E hg hF.instance'.holds
  row {Φ l fb D m dd n} hg hF _ _ _ hb _ j _ := noZ_row E hg hF.instance'.holds hb dd (j + 1)
  sup {Φ l D m dd} _ _ _ _ _ hs _ := by
    intro hl
    have : LooseZ (Φ.instance.path ++ [.label l, .position 0]) := by
      change LooseZ (Φ.instance.path ++ [Segment.label l] ++ [Segment.position 0]) at hl
      simpa using hl
    exact (unsettled_noLoose E hs (looseZ_row this)).elim
  list _ _ _ _ _ := trivial
  pend _ := trivial

/-! ## The entries of an answer and canonicalizing -/

variable {c : Ctx} {es : List Entry} {e : Entry}

/-- **The frame of every entry of an answer of `total` satisfies the check of the loose positions.** -/
theorem entry_noZ (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (NoZ c.prog A) e.place.frame := by
  have hA := hT.1
  have E := env_widening hS
  have hroot : (NoZ c.prog A).inst (.mk c.prog.root [] []) := fun ⟨i, hi, _⟩ => by simp [Instance.path] at hi
  refine hold_all' (C := NoZ c.prog A) hA (TotalLaw.placedIn hT) (HoldI.mk hroot (by simp))
    (fun i x hi hM hF => ?_) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    _ _ (List.mem_iff_getElem?.mp he).choose_spec
  have hmem := List.mem_of_getElem? hi
  obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
  have hg : GoodP (c.widening A L) A ⟨Φ, ex⟩ :=
    answer_good_widening hS (chOf c A L) hT _ hmem
  refine step_hold (C := NoZ c.prog A) hroot ?_ ?_ (fun _ _ _ _ _ _ _ => trivial) hM hF
    (hA.2 i _ hi)
  · intro f n args hx
    simp only at hx
    subst hx
    exact noZ_apply E hg hF.instance'.holds
  · intro l fb D m dd n hx _ _ _ hb _ j _
    simp only at hx
    subst hx
    exact noZ_row E hg hF.instance'.holds hb dd (j + 1)

/-- A loose position after a root `R'` with none of its own is one after a root `R` that ends in no
label. -/
theorem looseZ_swap {R R' x : Key} (hR' : ¬ LooseZ R')
    (hR : ∀ k l, k + 1 = R.length → R[k]? ≠ some (.label l)) (h : LooseZ (R' ++ x)) :
    LooseZ (R ++ x) := by
  rcases looseZ_append h with h0 | ⟨t, ht, hn⟩
  · exact (hR' h0).elim
  refine ⟨R.length + t, by rw [List.getElem?_append_right (by omega)]; simpa using ht, ?_⟩
  rintro ⟨k, l, hk, hl⟩
  rcases t with _ | t
  · rw [List.getElem?_append_left (by omega)] at hl
    exact hR k l (by omega) hl
  · apply hn
    refine ⟨R'.length + t, l, by omega, ?_⟩
    rw [List.getElem?_append_right (by omega)]
    rw [List.getElem?_append_right (by omega)] at hl
    rw [show k - R.length = t by omega] at hl
    simpa using hl

/-- The check under the swap of a root `R` that the frame is below for a root `R'` with no loose
position. -/
theorem noZ_swap {P : Program} {R R' : Key} (hR' : ¬ LooseZ R')
    (hR : ∀ k l, k + 1 = R.length → R[k]? ≠ some (.label l)) {Φ : Frame}
    (hF : HoldF (NoZ P A) Φ) (hb : oF (Below R R) Φ) : HoldF (NoZ P A) (rF (swapK R R') Φ) := by
  refine hold_rF (K := Below R R) (fun i hi ho => ?_) (fun _ _ _ _ _ => trivial) hF hb
  intro hl
  have hpre : R <+: i.path := (oI_path _ ho).elim id id
  have hp : (rI (swapK R R') i).path = R' ++ i.path.drop R.length := by
    rw [rI_path]; simp only [swapK, hpre, ↓reduceIte]
  rw [hp] at hl
  have hl' : LooseZ i.path := by
    have := looseZ_swap hR' hR hl
    rwa [List.prefix_iff_eq_append.mp hpre] at this
  obtain ⟨hs, hab⟩ := hi hl'
  refine ⟨by rw [rI_definition]; exact hs, fun D hD m hm hg => ?_⟩
  rw [rI_definition] at hD
  rw [rI_argument, Option.isSome_map]
  exact hab D hD m hm hg

/-- **Canonicalizing keeps the check of the loose positions**, when the roots met are roots. -/
theorem loop_noZ (E : Env w A L) {T : List Key} (hT : ∀ x ∈ T, ∃ dd, IsRoot w x dd) {s s' : Nat}
    {ρ π : Place} (h : Loop w T s ρ s' π) (hF : HoldF (NoZ w.ctx.prog A) ρ.frame) :
    HoldF (NoZ w.ctx.prog A) π.frame := by
  induction h with
  | refl => exact hF
  | @step s n s' π π' hf _ hin hb _ ih =>
    apply ih
    set R := (Place.path π).take n
    by_cases he : firstMet w T R = R
    · rw [next_self he]; exact hF
    · rw [next_swap he]
      have hmem : firstMet w T R ∈ T := List.mem_of_find?_eq_some (firstMet_met hin)
      obtain ⟨dd, hR'⟩ := hT _ hmem
      have hlast : ∀ k l, k + 1 = R.length → R[k]? ≠ some (.label l) := by
        intro k l hk hl
        obtain ⟨h2, l', -, hp⟩ := hf.1
        have hlen : R.length = n := by
          simp only [R, List.length_take]
          have := hf.1.le_length
          omega
        rw [List.getElem?_take_of_lt (by omega)] at hl
        rw [show n - 1 = k by omega, hl] at hp
        cases hp
      exact noZ_swap (isRoot_noLoose E hR') hlast hF (hb he)

/-! ## No position `0` below the innermost root -/

/-- **A key with no loose position has no position `0` after its innermost root.** -/
theorem noZero_drop {p : Key} {n : Nat} (hp : ¬ LooseZ p) (hin : Lemma.Link.QueryWorld.Innermost p n) :
    Segment.position 0 ∉ p.drop n := by
  intro hz
  obtain ⟨t, ht⟩ := List.getElem?_of_mem hz
  rw [List.getElem?_drop] at ht
  by_cases hlb : LabelBefore p (n + t)
  · obtain ⟨k, l, hk, hl⟩ := hlb
    have hr : RootAt p (n + t + 1) :=
      ⟨by omega, l, by rw [show n + t + 1 - 2 = k by omega]; exact hl,
        by rw [show n + t + 1 - 1 = n + t by omega]; exact ht⟩
    rcases hin with ⟨-, h0⟩ | ⟨-, hm⟩
    · exact h0 _ hr
    · have := hm _ hr
      omega
  · exact hp ⟨n + t, ht, hlb⟩

/-- **A `given` that no argument binds, at a good place in a frame that satisfies the check, has no
position `0` on its path after its innermost root** (`visit_given`: `has_zero(rel)` is false). -/
theorem given_noZero (E : Env w A L) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hg : GoodP w A ⟨Φ, .given l fb⟩) (hF : HoldF (NoZ w.ctx.prog A) Φ)
    (hb : Φ.instance.argument l = none) {n : Nat} (hin : Lemma.Link.QueryWorld.Innermost Φ.instance.path n) :
    Segment.position 0 ∉ Φ.instance.path.drop n :=
  noZero_drop (given_noLoose E hg hF.instance'.holds hb) hin

end Demand

end Lemma.Ir
