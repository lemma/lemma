module
public import Proofs.Cover.Nodes

/-! The instances that an answer makes. An instance is the root, the result of an application at a
place of the answer, or a row that the request made for a `given` that a place of the answer
reads. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-! ## The instances an answer makes -/

/-- The instance that an application makes in a frame: in the path of the frame, the
application and the positions of the elements that enclose it. -/
def applyInst (f n : Nat) (args : List (Nat × Expr)) (Φ : Frame) : Instance :=
  .mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
    (args.map fun a => (a.1, Thunk.pending a.2 Φ))

/-- The instances that an answer makes: the root; the instance of an application that an entry is
the place of; and a row of the rows that a request supplied for a `given`, in an instance that is
made, where the member has a list of those instances or rows as its type. -/
inductive Made (c : Ctx) (es : List Entry) : Instance → Prop where
  | root : Made c es c.rootInstance
  | apply {e : Entry} {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} (he : e ∈ es)
      (hp : e.place = ⟨Φ, .apply f n args⟩) : Made c es (applyInst f n args Φ)
  | row {e : Entry} {Φ : Frame} {l : Nat} {fb : Option Expr} {dd n j0 : Nat} {D : Definition}
      {m : MemberDecl} (hi : Made c es Φ.instance) (he : e ∈ es) (hp : e.place = ⟨Φ, .given l fb⟩)
      (hb : Φ.instance.argument l = none)
      (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hty : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))
      (hr : c.req (Φ.instance.path ++ [.label l]) = some (.rows n)) (hj : j0 < n) :
      Made c es (.mk dd (Φ.instance.path ++ [.label l, .position (j0 + 1)]) [])

/-! ## The frames of a node have instances of the set -/

theorem bodyFrames_inst (M : Memo) (op l : Expr) (S : Finset Frame) (I : Finset Instance)
    (h : ∀ Φ ∈ S, Φ.instance ∈ I) : ∀ Φ ∈ bodyFrames M op l S, Φ.instance ∈ I := by
  intro Φ hΦ
  unfold bodyFrames at hΦ
  obtain ⟨Φ0, h0, hΦ⟩ := Finset.mem_biUnion.mp hΦ
  have hi := h Φ0 h0
  split at hΦ
  · split at hΦ
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp (List.mem_toFinset.mp hΦ)
      exact hi
    · simp at hΦ
  · simp at hΦ


theorem kids_inst (M : Memo) (S : Finset Frame) (b : Bool) (a : Ann) (e : Expr)
    (I : Finset Instance) (h : ∀ Φ ∈ S, Φ.instance ∈ I) :
    ∀ c ∈ Expr.kids M S b a e, ∀ Φ ∈ c.2.2.2, Φ.instance ∈ I := by
  intro c hc Φ hΦ
  unfold Expr.kids at hc
  split at hc
  · split at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact h Φ hΦ
      · rw [List.mem_singleton] at hc
        subst hc
        exact bodyFrames_inst M _ _ S I h Φ hΦ
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
      exact h Φ hΦ
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact h Φ hΦ

theorem occS_inst (M : Memo) (I : Finset Instance) : ∀ (k : Nat) (S : Finset Frame)
    (b : Bool) (a : Ann) (e : Expr), (∀ Φ ∈ S, Φ.instance ∈ I) →
    ∀ ν ∈ Expr.occS M k S b a e, ∀ Φ ∈ ν.2.2.2, Φ.instance ∈ I
  | 0, S, b, a, e, h, ν, hν => by simp [Expr.occS] at hν
  | k + 1, S, b, a, e, h, ν, hν => by
    unfold Expr.occS at hν
    rcases List.mem_cons.mp hν with rfl | hν
    · exact h
    · obtain ⟨c, hc, hν⟩ := List.mem_flatMap.mp hν
      exact occS_inst M I k c.2.2.2 c.2.2.1 c.2.1 c.1
        (kids_inst M S b a e I h c hc) ν hν

theorem rootNodes_inst (M : Memo) (I : Finset Instance) (ro : Option Nat × Expr × Ann) :
    ∀ ν ∈ rootNodes M I ro, ∀ Φ ∈ ν.2.2.2, Φ.instance ∈ I := by
  apply occS_inst
  intro Φ hΦ
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hΦ
  exact hi

/-- The expression of a node is an expression of the occurrences of its root, with no frames. -/
theorem rootNodes_occ (M : Memo) (I : Finset Instance) (ro : Option Nat × Expr × Ann)
    (ν : Expr × Bool × Ann × Finset Frame) (hν : ν ∈ rootNodes M I ro) :
    ∃ o ∈ Expr.occ ro.2.2 ro.2.1, o.1 = ν.1 := by
  have h : (ν.1, ν.2.1, ν.2.2.1) ∈ Expr.occFuel (SizeOf.sizeOf ro.2.1 + 1) false ro.2.2 ro.2.1 := by
    rw [← occS_map M (SizeOf.sizeOf ro.2.1 + 1) (rootFrames I ro.1) false ro.2.2 ro.2.1]
    exact List.mem_map.mpr ⟨ν, hν, rfl⟩
  exact ⟨_, h, rfl⟩


/-! ## What a place of an answer is, from the occurrences -/

/-- A place that is an application and is among the places of the roots is an application of the
program. -/
theorem apply_app {P : Program} {A : Annotations} {M : Memo} {I : Nat → Finset Instance}
    {π : Place} (hπ : π ∈ rootPlaces P A M I) {f n : Nat} {args : List (Nat × Expr)}
    (hf : π.expr = .apply f n args) :
    ∃ a ∈ P.applications A, a.2.1 = f ∧ a.2.2.1 = args := by
  obtain ⟨d, D, ro, ν, hD, hro, hν, Φ, hΦ, rfl⟩ := mem_rootPlaces.mp hπ
  obtain ⟨o, ho, h1⟩ := rootNodes_occ M (I d) ro ν hν
  have hf' : o.1 = .apply f n args := h1.trans hf
  have hr : ro.2 ∈ D.roots A d := List.mem_map.mpr ⟨ro, hro, rfl⟩
  have hmem : o ∈ D.occs A d := List.mem_flatMap.mpr ⟨ro.2, hr, ho⟩
  have happ : (d, f, args, o.2.1, o.2.2) ∈ P.applications A := by
    unfold Program.applications
    refine List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
    refine List.mem_filterMap.mpr ⟨o, hmem, ?_⟩
    rw [hf']
  exact ⟨_, happ, rfl, rfl⟩

/-- A place that is a `given` among the places of the roots is the expression of the member that
it names, when the instance of its frame is one of the instances of its definition. -/
theorem given_member {P : Program} {A : Annotations} {M : Memo}
    {I : Nat → Finset Instance} (hwt : WellTyped P A)
    (hdef : ∀ d, ∀ j ∈ I d, j.definition = d) {π : Place} (hπ : π ∈ rootPlaces P A M I)
    {l : Nat} {fb : Option Expr} (hf : π.expr = .given l fb) {D : Definition} {m : MemberDecl}
    (hD : P.definitions[π.frame.instance.definition]? = some D) (hm : D.member l = some m) :
    m.expr.IsGiven := by
  obtain ⟨d, D', ro, ν, hD', hro, hν, Φ, hΦ, rfl⟩ := mem_rootPlaces.mp hπ
  have hd : Φ.instance.definition = d := hdef d _ (rootNodes_inst M (I d) ro ν hν Φ hΦ)
  simp only at hD hf
  rw [hd, hD'] at hD
  obtain rfl := Option.some.inj hD
  obtain ⟨o, ho, h1⟩ := rootNodes_occ M (I d) ro ν hν
  have hog : o.1 = .given l fb := h1.trans hf
  have hok := hwt.2.2 d D' hD'
  unfold Definition.rootsOf at hro
  rcases List.mem_append.mp hro with hro | hro
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hro
    have hmok := hok.2.1 m' hm'
    have h5 : o.1 = m'.expr := hmok.2.2.2.2.1 o ho (by rw [hog]; trivial)
    have h6 := hmok.2.2.2.2.2.1 l fb (hog.symm.trans h5 |>.symm ▸ rfl)
    have hmem := List.mem_of_find?_eq_some hm
    have hlab : m.label = l := by simpa using List.find?_some hm
    have : m = m' := by
      refine List.inj_on_of_nodup_map hok.1.1 hmem hm' ?_
      rw [hlab, h6]
    subst this
    rw [← h5, hog]
    trivial
  · exfalso
    obtain ⟨t, ht, hro⟩ := List.mem_flatMap.mp hro
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hro
    have hsz := (hok.2.2 t ht r hr).2.2.1
    apply hsz
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨o, ho, by rw [hog]; trivial⟩


/-! ## The instances that an answer makes are open to the request -/

theorem not_sizeOf_apply {P : Program} {I : Nat → Finset Instance} {π : Place} {f n : Nat}
    {args : List (Nat × Expr)} (hf : π.expr = .apply f n args) : π ∉ sizeOfPlaces P I := by
  intro h
  obtain ⟨d, D, j, t, r, _, _, _, _, rfl⟩ := mem_sizeOfPlaces.mp h
  simp at hf

theorem not_sizeOf_given {P : Program} {I : Nat → Finset Instance} {π : Place} {l : Nat}
    {fb : Option Expr} (hf : π.expr = .given l fb) : π ∉ sizeOfPlaces P I := by
  intro h
  obtain ⟨d, D, j, t, r, _, _, _, _, rfl⟩ := mem_sizeOfPlaces.mp h
  simp at hf

/-- An instance that an answer makes is open to the request, at every member with a `given` that
no argument binds (`Program.OpenTo`). -/
theorem Made_open {c : Ctx} {A : Annotations} {es : List Entry} {M : Memo}
    {I : Nat → Finset Instance} (hwt : WellTyped c.prog A)
    (hdef : ∀ d, ∀ j ∈ I d, j.definition = d)
    (hX : ∀ e ∈ es, e.place ∈ rootPlaces c.prog A M I ∨ e.place ∈ sizeOfPlaces c.prog I)
    {j : Instance} (hj : Made c es j) : ∀ l, j.argument l = none →
      (∃ (E : Definition) (mm : MemberDecl), c.prog.definitions[j.definition]? = some E ∧
        mm ∈ E.members ∧ mm.label = l ∧ mm.expr.IsGiven) → c.prog.OpenTo A j.definition l := by
  induction hj with
  | root => intro l _ _; exact Program.OpenTo.root l
  | @apply e Φ f n args he hp =>
    intro l hl _
    rcases hX e he with h | h
    · obtain ⟨a, ha, h1, h2⟩ := apply_app h (by rw [hp])
      refine Program.OpenTo.applied f l a ha h1 ?_
      intro hmem
      rw [h2] at hmem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
      have : (applyInst f n args Φ).argument x.1 ≠ none := by
        unfold Instance.argument applyInst Instance.arguments
        simp only [ne_eq, Option.map_eq_none_iff, List.find?_eq_none, not_forall]
        exact ⟨(x.1, Thunk.pending x.2 Φ), List.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩
      exact this hl
    · exact absurd h (not_sizeOf_apply (by rw [hp]))
  | @row e Φ l fb dd n j0 D m hi he hp hb hD hm hty hr hj0 ih =>
    intro l' _ ⟨E, mm, hE, hmm, hmlab, hmg⟩
    have hπ : e.place ∈ rootPlaces c.prog A M I := by
      rcases hX e he with h | h
      · exact h
      · exact absurd h (not_sizeOf_given (by rw [hp]))
    have hg : m.expr.IsGiven :=
      given_member hwt hdef hπ (by rw [hp]) (by rw [hp]; exact hD) hm
    have hmem := List.mem_of_find?_eq_some hm
    have hlab : m.label = l := by simpa using List.find?_some hm
    have ho := ih l hb ⟨D, m, hD, hmem, hlab, hg⟩
    exact Program.OpenTo.row dd l' _ l D m hD hmem hlab hg ho hty E mm hE hmm hmlab hmg

/-- An instance that an answer makes, of a definition, is the root, or the instance of an
application of the definition at a place of the answer, or a row that a request supplied, in which
case a member open to the request is a list of the instances of the definition. -/
theorem Made_cases {c : Ctx} {A : Annotations} {es : List Entry} {M : Memo}
    {I : Nat → Finset Instance} (hwt : WellTyped c.prog A)
    (hdef : ∀ d, ∀ j ∈ I d, j.definition = d)
    (hX : ∀ e ∈ es, e.place ∈ rootPlaces c.prog A M I ∨ e.place ∈ sizeOfPlaces c.prog I)
    {j : Instance} (hj : Made c es j) {d : Nat} (hd : j.definition = d) :
    (j = c.rootInstance ∧ d = c.prog.root) ∨
    (∃ (e : Entry) (Φ : Frame) (n : Nat) (args : List (Nat × Expr)), e ∈ es ∧
      e.place = ⟨Φ, .apply d n args⟩ ∧ j = applyInst d n args Φ) ∨
    (∃ (k : Key) (n j0 : Nat), c.req k = some (.rows n) ∧ j0 < n ∧
      j = .mk d (k ++ [.position (j0 + 1)]) [] ∧ c.prog.RequestRows A d) := by
  cases hj with
  | root => exact Or.inl ⟨rfl, hd.symm⟩
  | @apply e Φ f n args he hp =>
    refine Or.inr (Or.inl ⟨e, Φ, n, args, he, ?_, ?_⟩)
    · rw [hp]; subst hd; rfl
    · subst hd; rfl
  | @row e Φ l fb dd n j0 D m hi he hp hb hD hm hty hr hj0 =>
    refine Or.inr (Or.inr ⟨Φ.instance.path ++ [.label l], n, j0, hr, hj0, ?_, ?_⟩)
    · have : dd = d := hd
      subst this
      simp
    · have hπ : e.place ∈ rootPlaces c.prog A M I := by
        rcases hX e he with h | h
        · exact h
        · exact absurd h (not_sizeOf_given (by rw [hp]))
      have hg : m.expr.IsGiven :=
        given_member hwt hdef hπ (by rw [hp]) (by rw [hp]; exact hD) hm
      have hmem := List.mem_of_find?_eq_some hm
      have hlab : m.label = l := by simpa using List.find?_some hm
      have ho := Made_open hwt hdef hX hi l hb ⟨D, m, hD, hmem, hlab, hg⟩
      have hdd : dd = d := hd
      subst hdd
      exact ⟨Φ.instance.definition, D, m, hD, hmem, hg, by rw [hlab]; exact ho, hty⟩


/-! ## The instances of the applications -/

/-- The instances that the application of a node makes of the definition `d`, in the frames of its
scope, as `g` makes them from the name and the arguments of the application and the frame. -/
noncomputable def nodeInsts (g : Nat → List (Nat × Expr) → Frame → Instance) (d : Nat)
    (ν : Expr × Bool × Ann × Finset Frame) : Finset Instance :=
  match ν.1 with
  | .apply f n args => if f = d then ν.2.2.2.image (g n args) else ∅
  | _ => ∅

/-- Every node of every root of the program. -/
noncomputable def allNodes (P : Program) (A : Annotations) (M : Memo)
    (I : Nat → Finset Instance) : List (Expr × Bool × Ann × Finset Frame) :=
  (P.definitions.zipIdx).flatMap fun p => (p.1.rootsOf A p.2).flatMap fun ro =>
    rootNodes M (I p.2) ro

/-- The instances that the applications of `d` in the nodes of a list make. -/
noncomputable def appInsts (g : Nat → List (Nat × Expr) → Frame → Instance) (d : Nat) :
    List (Expr × Bool × Ann × Finset Frame) → Finset Instance
  | [] => ∅
  | ν :: ns => nodeInsts g d ν ∪ appInsts g d ns

theorem mem_appInsts {g : Nat → List (Nat × Expr) → Frame → Instance} {d : Nat} {j : Instance} :
    ∀ ns : List (Expr × Bool × Ann × Finset Frame),
      j ∈ appInsts g d ns ↔ ∃ ν ∈ ns, j ∈ nodeInsts g d ν
  | [] => by simp [appInsts]
  | ν :: ns => by
    rw [appInsts, Finset.mem_union, mem_appInsts ns]
    simp

end BoundProof

end Lemma.Ir
