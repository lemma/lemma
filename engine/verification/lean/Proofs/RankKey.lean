module
public import Specification.Ir.Theorems
public import Proofs.RankOcc

/-! The order of places (`Ranked`): a place that reads nothing is below every other; then the
rank, then the number of request keys below the instance at ranks that project to children
or the path length at ranks that inherit an owner argument,
then the layer. The rank and the layer of a place are the least of its occurrences tied to its frame
(`OccR`), and of a size that a unit reads the rank of the unit. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A place whose rule reads nothing, whatever the memo: a literal, `self`, a list, an application,
and a `given` that is bound by no argument and is supplied as a row count, or has no value at all
(no value, no fallback). -/
def Place.Term (c : Ctx) (π : Place) : Prop :=
  match π.expr with
  | .boolean _ => True
  | .number _ => True
  | .text _ => True
  | .self => True
  | .apply .. => True
  | .given l fb =>
    π.frame.instance.argument l = none ∧
      ((∃ n, c.req (π.frame.instance.path ++ [.label l]) = some (.rows n)) ∨
        (c.req (π.frame.instance.path ++ [.label l]) = none ∧ fb = none))
  | _ => False

/-- A supplied row count reads nothing. -/
theorem ReadsSup.rows_reads {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {n : Nat} {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T (.rows n) rs o) :
    rs = [] := by
  cases h <;> rfl

/-- The rule of a place that reads nothing reads nothing. -/
theorem Place.Term.reads {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hT : π.Term c) (hs : Step c M π rs o) : rs = [] := by
  rcases π with ⟨Φ, e⟩
  cases hs <;> simp only [Place.Term] at hT <;> try rfl
  case givenBound hb ht => simp_all
  case givenSupplied hb hD hm hr h =>
    rcases hT with ⟨-, ⟨n, hn⟩ | ⟨hn, -⟩⟩
    · rw [hn] at hr
      simp only [Option.some.injEq] at hr
      subst hr
      exact ReadsSup.rows_reads h
    · rw [hn] at hr; simp at hr
  case givenFallback hb hr h =>
    rcases hT with ⟨-, ⟨n, hn⟩ | ⟨hn, hf⟩⟩
    · rw [hn] at hr; simp at hr
    · simp at hf

/-- The keys of the request below a path. -/
noncomputable def Ctx.keysBelow (c : Ctx) (p : Key) : Nat :=
  Set.ncard {k | c.req k ≠ none ∧ p <+: k}

/-- A row of an instance has fewer keys of the request below it than the instance, when the request
has a key for the list the row is of. -/
theorem Ctx.keysBelow_row_lt {c : Ctx} (h : {k | c.req k ≠ none}.Finite) {p : Key} {l j : Nat}
    (hl : c.req (p ++ [.label l]) ≠ none) :
    c.keysBelow (p ++ [.label l, .position j]) < c.keysBelow p := by
  unfold Ctx.keysBelow
  refine Set.ncard_lt_ncard ⟨fun k hk => ⟨hk.1, ?_⟩, fun hsub => ?_⟩
    (h.subset fun k (hk : c.req k ≠ none ∧ p <+: k) => hk.1)
  · obtain ⟨t, rfl⟩ := hk.2
    exact ⟨[.label l, .position j] ++ t, by simp⟩
  · have := hsub ⟨hl, ⟨[.label l], rfl⟩⟩
    obtain ⟨t, ht⟩ := this.2
    have := congrArg List.length ht
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega

theorem Ctx.Intake.row_lt {c : Ctx} (h : c.Intake) {p : Key} {l j : Nat}
    (hl : c.req (p ++ [.label l]) ≠ none) :
    c.keysBelow (p ++ [.label l, .position j]) < c.keysBelow p :=
  Ctx.keysBelow_row_lt h.finite hl

theorem Ctx.keysBelow_append {c : Ctx} (h : {k | c.req k ≠ none}.Finite) (p q : Key) :
    c.keysBelow (p ++ q) ≤ c.keysBelow p := by
  unfold Ctx.keysBelow
  refine Set.ncard_le_ncard ?_ (h.subset fun _ h => h.1)
  rintro k ⟨h,r,rfl⟩
  exact ⟨h,q ++ r,by simp⟩

/-- The ranks and layers of the occurrences of a place that are tied to its frame. The size of a
unit that a unit or a supplied amount reads has the rank of the unit. -/
def Ctx.Tied (c : Ctx) (A : Annotations) (π : Place) (r l : Nat) : Prop :=
  ∃ (d : Nat) (Γ : Scope) (ops : List (Nat × Nat)) (a : Ann),
    d = π.frame.instance.definition ∧
    OccR c.prog A d Γ ops π.frame.operators π.frame.owner π.expr a ∧
      match π.expr with
      | .sizeOf m u => r = A.unitRank π.frame.instance.definition m u ∧ l = 0
      | _ => a.rank = r ∧ a.layer = l

/-- The rank of a place: the least of its tied occurrences. -/
noncomputable def Ctx.rankOf (c : Ctx) (A : Annotations) (π : Place) : Nat :=
  sInf {r | ∃ l, c.Tied A π r l}

/-- The layer of a place: the least of its tied occurrences of that rank. -/
noncomputable def Ctx.layerOf (c : Ctx) (A : Annotations) (π : Place) : Nat :=
  sInf {l | c.Tied A π (c.rankOf A π) l}

noncomputable def Ctx.rowHeight (c : Ctx) (A : Annotations) (k : Nat) (i : Instance) : Nat :=
  if c.Descends A i.definition k then c.keysBelow i.path else i.path.length

/-- Applications decrease the rank. Equal-rank row arguments decrease
the distance to the root, since that rank has no downward projection. -/
def Ctx.ArgumentBelow (c : Ctx) (A : Annotations) (i j : Instance) (r k : Nat) : Prop :=
  r < k ∨ (r = k ∧ c.rowHeight A k i < c.rowHeight A k j)

/-- The key of a place. -/
noncomputable def Ctx.key (c : Ctx) (A : Annotations) (π : Place) : Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat :=
  toLex (if π.Term c then 0 else 1,
    toLex (c.rankOf A π, toLex (c.rowHeight A (c.rankOf A π) π.frame.instance, c.layerOf A π)))

/-- A place is lower than another when its key is. -/
def Ctx.Lower (c : Ctx) (A : Annotations) (π' π : Place) : Prop := c.key A π' < c.key A π

/-- The order of places is transitive. -/
theorem Ctx.lower_trans (c : Ctx) (A : Annotations) {a b d : Place} (h : c.Lower A a b)
    (h' : c.Lower A b d) : c.Lower A a d := lt_trans h h'

/-- The order of places is well founded. -/
theorem Ctx.lower_wf (c : Ctx) (A : Annotations) : WellFounded (c.Lower A) :=
  (InvImage.wf (c.key A) wellFounded_lt)

/-- A place with a tied occurrence has a tied occurrence of its rank and layer. -/
theorem Ctx.tied_least {c : Ctx} {A : Annotations} {π : Place} (h : ∃ r l, c.Tied A π r l) :
    c.Tied A π (c.rankOf A π) (c.layerOf A π) := by
  obtain ⟨r, l, hr⟩ := h
  have h1 : c.rankOf A π ∈ {r | ∃ l, c.Tied A π r l} := Nat.sInf_mem ⟨r, l, hr⟩
  obtain ⟨l1, hl1⟩ := h1
  exact Nat.sInf_mem (s := {l | c.Tied A π (c.rankOf A π) l}) ⟨l1, hl1⟩

theorem Ctx.rankOf_le {c : Ctx} {A : Annotations} {π : Place} {r l : Nat} (h : c.Tied A π r l) :
    c.rankOf A π ≤ r := Nat.sInf_le ⟨l, h⟩

theorem Ctx.layerOf_le {c : Ctx} {A : Annotations} {π : Place} {l : Nat}
    (h : c.Tied A π (c.rankOf A π) l) : c.layerOf A π ≤ l := Nat.sInf_le h

/-- A place is below another when it has a tied occurrence below each tied occurrence of the other,
the one that the other has in the instance of its frame or in one with fewer keys. -/
theorem Ctx.key_lt {c : Ctx} {A : Annotations} {π π' : Place} (hne : ∃ r l, c.Tied A π r l)
    (hnt : ¬ π.Term c)
    (hb : ∀ r l, c.Tied A π r l → ∃ r' l', c.Tied A π' r' l' ∧
      (r' < r ∨ (r' = r ∧ c.rowHeight A r π'.frame.instance < c.rowHeight A r π.frame.instance) ∨
        (r' = r ∧ c.rowHeight A r π'.frame.instance = c.rowHeight A r π.frame.instance ∧ l' < l))) :
    c.Lower A π' π := by
  have h0 := Ctx.tied_least hne
  obtain ⟨r', l', ht', hlt⟩ := hb _ _ h0
  have hr' := Ctx.rankOf_le ht'
  unfold Ctx.Lower Ctx.key
  simp only [hnt, ite_false, Prod.Lex.toLex_lt_toLex]
  by_cases hf : π'.Term c
  · simp [hf]
  · simp only [hf, ite_false, lt_self_iff_false, true_and, false_or]
    rcases hlt with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left; omega
    · rcases Nat.lt_or_ge (c.rankOf A π') (c.rankOf A π) with h | h
      · left; exact h
      · right
        have : c.rankOf A π' = c.rankOf A π := by omega
        exact ⟨this, Or.inl (by rw [this]; exact h2)⟩
    · rcases Nat.lt_or_ge (c.rankOf A π') (c.rankOf A π) with h | h
      · left; exact h
      · right
        have : c.rankOf A π' = c.rankOf A π := by omega
        refine ⟨this, Or.inr ⟨by rw [this]; exact h2, ?_⟩⟩
        have hl : c.Tied A π' (c.rankOf A π') l' := by rw [this]; rw [h1] at ht'; exact ht'
        have := Ctx.layerOf_le hl
        omega

/-- The tied occurrence of a place that is no size is an occurrence of its expression. -/
theorem Ctx.tied_of_occ {c : Ctx} {A : Annotations} {π : Place} {d : Nat} {Γ : Scope}
    {ops : List (Nat × Nat)} {a : Ann} (hs : ∀ m u, π.expr ≠ .sizeOf m u)
    (hd : d = π.frame.instance.definition)
    (h : OccR c.prog A d Γ ops π.frame.operators π.frame.owner π.expr a) :
    c.Tied A π a.rank a.layer := by
  refine ⟨d, Γ, ops, a, hd, h, ?_⟩
  rcases π with ⟨Φ, e⟩
  cases e <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (hs _ _)

/-- A part of a tied expression, with no body and no `given`, in the same frame, is tied below it. -/
theorem Ctx.tied_part {c : Ctx} {A : Annotations} (hR : RankedProgram c.prog A) {Φ : Frame}
    {e p : Expr} {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)} {a : Ann}
    (hd : d = Φ.instance.definition)
    (h : OccR c.prog A d Γ ops Φ.operators Φ.owner e a) (hp : p ∈ e.parts)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hs : ∀ m u, p ≠ .sizeOf m u) :
    ∃ pa : Ann, c.Tied A ⟨Φ, p⟩ pa.rank pa.layer ∧ pa.Below a := by
  obtain ⟨pa, hmem, hb⟩ := (h.ranked hR).exists_part hp
  exact ⟨pa, Ctx.tied_of_occ hs hd (OccR.part h hmem hn hg), hb⟩

/-- The list operand of a tied list operator, in the same frame, is tied below it. -/
theorem Ctx.tied_operand {c : Ctx} {A : Annotations} (hR : RankedProgram c.prog A) {Φ : Frame}
    {e l b : Expr} {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)} {a : Ann}
    (hd : d = Φ.instance.definition)
    (h : OccR c.prog A d Γ ops Φ.operators Φ.owner e a) (hb : e.bodyOp? = some (l, b))
    (hs : ∀ m u, l ≠ .sizeOf m u) :
    ∃ al : Ann, c.Tied A ⟨Φ, l⟩ al.rank al.layer ∧ al.Below a := by
  have hr := h.ranked hR
  have hl := hr.length_eq
  rw [Expr.parts_of_bodyOp hb] at hl
  obtain ⟨al, ab, hp⟩ : ∃ al ab, a.parts = [al, ab] := by
    match hp : a.parts, hl with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  exact ⟨al, Ctx.tied_of_occ hs hd (OccR.operand h hb hp), (hr.body_inv hb hp).1⟩

/-- The body of a tied list operator, in the frame extended by an element, is tied below it. -/
theorem Ctx.tied_body {c : Ctx} {A : Annotations} (hR : RankedProgram c.prog A) {Φ : Frame}
    {e l b : Expr} {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)} {a : Ann}
    (hd : d = Φ.instance.definition)
    (h : OccR c.prog A d Γ ops Φ.operators Φ.owner e a) (hb : e.bodyOp? = some (l, b))
    (hs : ∀ m u, b ≠ .sizeOf m u) (t : Thunk) (j : Nat) :
    ∃ ab : Ann, c.Tied A ⟨Φ.extend e t j, b⟩ ab.rank ab.layer ∧ ab.Below a := by
  have hr := h.ranked hR
  have hl := hr.length_eq
  rw [Expr.parts_of_bodyOp hb] at hl
  obtain ⟨al, ab, hp⟩ : ∃ al ab, a.parts = [al, ab] := by
    match hp : a.parts, hl with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  obtain ⟨-, hbb, E, T₀, hT, hty, hrb⟩ := hr.body_inv hb hp
  exact ⟨ab, Ctx.tied_of_occ hs hd (OccR.body h hb hp hT hty hrb), hbb⟩

/-- What a place reads in its own frame, a part of its expression, is lower. -/
theorem Ctx.lower_part {c : Ctx} {A : Annotations} (hR : RankedProgram c.prog A) {Φ : Frame}
    {e p : Expr} (hp : p ∈ e.parts) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hs : ∀ m u, p ≠ .sizeOf m u) (hse : ∀ m u, e ≠ .sizeOf m u)
    (hne : ∃ r l, c.Tied A ⟨Φ, e⟩ r l) (hnt : ¬ (⟨Φ, e⟩ : Place).Term c) :
    c.Lower A ⟨Φ, p⟩ ⟨Φ, e⟩ := by
  refine Ctx.key_lt hne hnt fun r l ⟨d, Γ, ops, a, hd, hocc, hm⟩ => ?_
  have hm' : a.rank = r ∧ a.layer = l := by
    cases e <;> first | exact hm | exact absurd rfl (hse _ _)
  obtain ⟨pa, hpa, hb⟩ := Ctx.tied_part hR hd hocc hp hn hg hs
  refine ⟨_, _, hpa, ?_⟩
  rcases hb with h | ⟨h1, h2⟩
  · left; omega
  · right; right; exact ⟨by omega, rfl, by omega⟩

/-- The list operand of a place that is a list operator, read in its own frame, is lower. -/
theorem Ctx.lower_operand {c : Ctx} {A : Annotations} (hR : RankedProgram c.prog A) {Φ : Frame}
    {e l b : Expr} (hb : e.bodyOp? = some (l, b)) (hs : ∀ m u, l ≠ .sizeOf m u)
    (hse : ∀ m u, e ≠ .sizeOf m u)
    (hne : ∃ r l, c.Tied A ⟨Φ, e⟩ r l) (hnt : ¬ (⟨Φ, e⟩ : Place).Term c) :
    c.Lower A ⟨Φ, l⟩ ⟨Φ, e⟩ := by
  refine Ctx.key_lt hne hnt fun r l' ⟨d, Γ, ops, a, hd, hocc, hm⟩ => ?_
  have hm' : a.rank = r ∧ a.layer = l' := by
    cases e <;> first | exact hm | exact absurd rfl (hse _ _)
  obtain ⟨pa, hpa, hb⟩ := Ctx.tied_operand hR hd hocc hb hs
  refine ⟨_, _, hpa, ?_⟩
  rcases hb with h | ⟨h1, h2⟩
  · left; omega
  · right; right; exact ⟨by omega, rfl, by omega⟩

/-- The body of a place that is a list operator, in the frame of an element, is lower. -/
theorem Ctx.lower_body {c : Ctx} {A : Annotations} (hR : RankedProgram c.prog A) {Φ : Frame}
    {e l b : Expr} (hb : e.bodyOp? = some (l, b)) (hs : ∀ m u, b ≠ .sizeOf m u)
    (hse : ∀ m u, e ≠ .sizeOf m u) (t : Thunk) (j : Nat)
    (hne : ∃ r l, c.Tied A ⟨Φ, e⟩ r l) (hnt : ¬ (⟨Φ, e⟩ : Place).Term c) :
    c.Lower A ⟨Φ.extend e t j, b⟩ ⟨Φ, e⟩ := by
  refine Ctx.key_lt hne hnt fun r l' ⟨d, Γ, ops, a, hd, hocc, hm⟩ => ?_
  have hm' : a.rank = r ∧ a.layer = l' := by
    cases e <;> first | exact hm | exact absurd rfl (hse _ _)
  obtain ⟨pa, hpa, hb⟩ := Ctx.tied_body hR hd hocc hb hs t j
  refine ⟨_, _, hpa, ?_⟩
  rcases hb with h | ⟨h1, h2⟩
  · left; omega
  · right; right; exact ⟨by omega, rfl, by omega⟩

/-- The member of a place that is a name, read in its instance, is lower. -/
theorem Ctx.lower_name {c : Ctx} {A : Annotations} (hR : RankedProgram c.prog A) {Φ : Frame}
    {l : Nat} {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hs : ∀ m' u, m.expr ≠ .sizeOf m' u)
    (hne : ∃ r l', c.Tied A ⟨Φ, .name l⟩ r l') (hnt : ¬ (⟨Φ, .name l⟩ : Place).Term c) :
    c.Lower A ⟨Φ.instance.frame l, m.expr⟩ ⟨Φ, .name l⟩ := by
  refine Ctx.key_lt hne hnt fun r l' ⟨d, Γ, ops, a, hd, hocc, hm'⟩ => ?_
  have hm' : a.rank = r ∧ a.layer = l' := hm'
  have hb := (hocc.ranked hR).name_inv
  have hdef := hocc.definition
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  have hd' : d = Φ.instance.definition := hd
  subst hd'
  rw [hdef] at hb
  have hocc' : OccR c.prog A Φ.instance.definition ⟨Φ.instance.definition, []⟩ []
      (Φ.instance.frame l).operators (Φ.instance.frame l).owner m.expr
      (A.member Φ.instance.definition m.label) := by
    rw [Instance.frame] at *
    simp only [Frame.operators, Frame.bound, Frame.owner, List.map_nil]
    rw [← hlab]
    exact OccR.member hD hmem
  have ht := Ctx.tied_of_occ (c := c) (A := A) (π := ⟨Φ.instance.frame l, m.expr⟩) hs rfl hocc'
  refine ⟨_, _, ht, ?_⟩
  rw [hlab] at ht
  rcases hb with h | ⟨h1, h2⟩
  · left; rw [hlab]; omega
  · right; right; rw [hlab]; exact ⟨by omega, rfl, by omega⟩

/-- The row of a unit in the table of a definition is a row of a table of the definition. -/
theorem Definition.size_mem {D : Definition} {m u : Nat} {e : Expr} (h : D.size m u = some e) :
    ∃ t ∈ D.tables, ∃ r ∈ t.rows, t.measure = m ∧ r.name = u ∧ r.size = e := by
  unfold Definition.size at h
  rcases ht : D.tables.find? (·.measure = m) with _ | t
  · simp [ht] at h
  · rw [ht] at h
    simp only [Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact ⟨t, List.mem_of_find?_eq_some ht, r, List.mem_of_find?_eq_some hr,
      by simpa using List.find?_some ht, by simpa using List.find?_some hr, rfl⟩

/-- The size of a unit, read by the place of the unit, is lower. -/
theorem Ctx.lower_sizeOf {c : Ctx} {A : Annotations} (hR : RankedProgram c.prog A) {Φ : Frame}
    {m u : Nat} {D : Definition} {e : Expr}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (he : D.size m u = some e)
    (hΦ : Φ = Φ.instance.sizeFrame) (hs : ∀ m' u', e ≠ .sizeOf m' u')
    (hne : ∃ r l', c.Tied A ⟨Φ, .sizeOf m u⟩ r l') (hnt : ¬ (⟨Φ, .sizeOf m u⟩ : Place).Term c) :
    c.Lower A ⟨Φ, e⟩ ⟨Φ, .sizeOf m u⟩ := by
  refine Ctx.key_lt hne hnt fun r l' ⟨d, Γ, ops, a, hd, hocc, hm'⟩ => ?_
  have hm'' : r = A.unitRank Φ.instance.definition m u ∧ l' = 0 := hm'
  obtain ⟨t, ht, row, hr, rfl, rfl, rfl⟩ := Definition.size_mem he
  have hocc' : OccR c.prog A Φ.instance.definition ⟨Φ.instance.definition, []⟩ []
      Φ.operators Φ.owner row.size (A.size Φ.instance.definition t.measure row.name) := by
    rw [hΦ]
    exact OccR.size hD ht hr
  have htd := Ctx.tied_of_occ (c := c) (A := A) (π := ⟨Φ, row.size⟩) hs rfl hocc'
  refine ⟨_, _, htd, Or.inl ?_⟩
  have := (hR _ _ hD).2 t ht row hr
  omega

/-- The frame of the list operator that binds the `k`-th binder: the same instance, the binders
outside it. -/
def Frame.outside (Φ : Frame) (k : Nat) : Frame := .mk Φ.instance (Φ.bound.drop (k + 1)) Φ.owner

/-- A binder is not below its list operand: each tied occurrence of the place of a binder has above
it a tied occurrence of the list operand of the operator that binds it, in the frame outside. -/
theorem Ctx.binder_ge {c : Ctx} {A : Annotations} (hR : RankedProgram c.prog A) {Φ : Frame} {k : Nat}
    {op l b : Expr} (hop : Φ.operators[k]? = some op) (hb : op.bodyOp? = some (l, b))
    (hs : ∀ m u, l ≠ .sizeOf m u) {r l' : Nat} (h : c.Tied A ⟨Φ, .binder k⟩ r l') :
    ∃ r' l'', c.Tied A ⟨Φ.outside k, l⟩ r' l'' ∧ (r' < r ∨ (r' = r ∧ l'' ≤ l')) := by
  obtain ⟨d, Γ, ops, a, hd, hocc, hm⟩ := h
  have hm' : a.rank = r ∧ a.layer = l' := hm
  obtain ⟨Γ', ops', a_op, al, ab, l₀, b₀, h1, h2, h3, h4⟩ := hocc.operatorAt k hop
  have hrk := (hocc.ranked hR).binder_inv h4
  rw [hb] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have hocc' : OccR c.prog A d Γ' ops' (Φ.outside k).operators (Φ.outside k).owner op a_op := by
    have : (Φ.outside k).operators = Φ.operators.drop (k + 1) := by
      simp [Frame.outside, Frame.operators, Frame.bound, List.map_drop]
    rw [this]; exact h1
  have ht := Ctx.tied_of_occ (c := c) (A := A) (π := ⟨Φ.outside k, l⟩) hs hd (OccR.operand hocc' hb h3)
  refine ⟨_, _, ht, ?_⟩
  simp only at hrk
  omega

/-- A place with a tied occurrence not above a tied occurrence of another place in the same instance,
and that is no `Term`, has a key not below the key of the other. -/
theorem Ctx.key_le {c : Ctx} {A : Annotations} {π π' : Place} (hne : ∃ r l, c.Tied A π r l)
    (hnt : ¬ π.Term c) (hp : π'.frame.instance = π.frame.instance)
    (hb : ∀ r l, c.Tied A π r l → ∃ r' l', c.Tied A π' r' l' ∧ (r' < r ∨ (r' = r ∧ l' ≤ l))) :
    c.key A π' ≤ c.key A π := by
  have h0 := Ctx.tied_least hne
  obtain ⟨r', l', ht', hlt⟩ := hb _ _ h0
  have hr' := Ctx.rankOf_le ht'
  unfold Ctx.key
  rw [hp]
  by_cases hf : π'.Term c
  · apply le_of_lt
    simp [hf, hnt, Prod.Lex.toLex_lt_toLex]
  · simp only [hf, hnt, ite_false, Prod.Lex.toLex_le_toLex, true_and]
    simp only [lt_self_iff_false, false_or]
    rcases hlt with h1 | ⟨h1, h2⟩
    · left; omega
    · rcases Nat.lt_or_ge (c.rankOf A π') (c.rankOf A π) with h | h
      · left; exact h
      · right
        have : c.rankOf A π' = c.rankOf A π := by omega
        refine ⟨this, ?_⟩
        simp only [this, lt_self_iff_false, false_or, true_and]
        have hl : c.Tied A π' (c.rankOf A π') l' := by rw [this]; rw [h1] at ht'; exact ht'
        have := Ctx.layerOf_le hl
        omega

/-- What is below the list operand of the operator that binds a binder is below the binder. -/
theorem Ctx.lower_binder {c : Ctx} {A : Annotations} (hR : RankedProgram c.prog A) {Φ : Frame}
    {k : Nat} {op l b : Expr} (hop : Φ.operators[k]? = some op) (hb : op.bodyOp? = some (l, b))
    (hs : ∀ m u, l ≠ .sizeOf m u) (hne : ∃ r l', c.Tied A ⟨Φ, .binder k⟩ r l') {κ : Place}
    (hκ : c.Lower A κ ⟨Φ.outside k, l⟩) : c.Lower A κ ⟨Φ, .binder k⟩ :=
  lt_of_lt_of_le hκ (Ctx.key_le hne (by simp [Place.Term]) rfl fun _ _ h =>
    Ctx.binder_ge hR hop hb hs h)

/-- The member that a projection reads in the instance its operand has is lower: of a lower rank, or
in a row of the instance of the frame, with fewer keys of the request below it. -/
theorem Ctx.lower_project {c : Ctx} {A : Annotations} (hR : RankedProgram c.prog A)
    (hI : c.Intake) {Φ : Frame} {e : Expr} {l : Nat} {s : Finset Nat} {ty : Ty} {j : Instance}
    {D : Definition} {m : MemberDecl} (hD : c.prog.definitions[j.definition]? = some D)
    (hm : D.member l = some m) (hs : ∀ m' u, m.expr ≠ .sizeOf m' u)
    (hT : ∀ (d : Nat) (Γ : Scope) (ops : List (Nat × Nat)) (a : Ann),
      d = Φ.instance.definition →
      OccR c.prog A d Γ ops Φ.operators Φ.owner (.project e l s ty) a →
      Typed c.prog Γ e (.elem (.inst s)))
    (hjs : ∀ (d : Nat) (Γ : Scope) (al : Ann), FrameTy c.prog A Φ Γ →
      Occ c.prog A d Γ e al → Typed c.prog Γ e (.elem (.inst s)) → j.definition ∈ s)
    (hF : ∀ (x : Expr) (d : Nat) (Γ : Scope) (ops : List (Nat × Nat)) (a : Ann),
      d = Φ.instance.definition → OccR c.prog A d Γ ops Φ.operators Φ.owner x a →
      FrameTy c.prog A Φ Γ)
    (hrow : ∀ (d : Nat) (Γ : Scope) (al : Ann), FrameTy c.prog A Φ Γ →
      Occ c.prog A d Γ e al → Typed c.prog Γ e (.elem (.row j.definition)) →
      j.definition = Φ.instance.definition ∧ ∃ l₀ q, j.path = Φ.instance.path ++ [.label l₀, .position q] ∧
        c.req (Φ.instance.path ++ [.label l₀]) ≠ none)
    (hne : ∃ r l', c.Tied A ⟨Φ, .project e l s ty⟩ r l')
    (hnt : ¬ (⟨Φ, .project e l s ty⟩ : Place).Term c) :
    c.Lower A ⟨j.frame l, m.expr⟩ ⟨Φ, .project e l s ty⟩ := by
  refine Ctx.key_lt hne hnt fun r l' ⟨d, Γ, ops, a, hd, hocc, hm'⟩ => ?_
  have hm' : a.rank = r ∧ a.layer = l' := hm'
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  have hocc' : OccR c.prog A j.definition ⟨j.definition, []⟩ []
      (j.frame l).operators (j.frame l).owner m.expr (A.member j.definition m.label) := by
    simp only [Instance.frame, Frame.operators, Frame.bound, Frame.owner, List.map_nil]
    rw [← hlab]
    exact OccR.member hD hmem
  have ht := Ctx.tied_of_occ (c := c) (A := A) (π := ⟨j.frame l, m.expr⟩) hs rfl hocc'
  rw [hlab] at ht
  refine ⟨_, _, ht, ?_⟩
  have hmemp : e ∈ (Expr.project e l s ty).parts := by simp [Expr.parts]
  obtain ⟨pa, hpa, -⟩ := (hocc.ranked hR).exists_part hmemp
  have hFT := hF _ d Γ ops a hd hocc
  have hoccE := (OccR.part hocc hpa (by rfl) (by simp [Expr.IsGiven])).toOcc
  rcases (hocc.ranked hR).project_inv _ (hjs d Γ pa hFT hoccE (hT d Γ ops a hd hocc)) with
    h | ⟨hty, h⟩
  · left; omega
  · rcases Nat.lt_or_ge (A.member j.definition l).rank a.rank with h' | h'
    · left; omega
    · right; left
      refine ⟨by omega, ?_⟩
      obtain ⟨same, l₀, q, hq, hreq⟩ := hrow d Γ pa hFT hoccE hty
      have down : c.Descends A d r := ⟨Γ,ops,_,_,e,l,s,ty,a,hocc,hm'.1,j.definition,
        hjs d Γ pa hFT hoccE (hT d Γ ops a hd hocc), by omega⟩
      have defn : d = Φ.instance.definition := hd
      rw [defn] at down
      change c.rowHeight A r j < c.rowHeight A r Φ.instance
      simp only [Ctx.rowHeight, same, down, ↓reduceIte, hq]
      exact hI.row_lt hreq

end Lemma.Ir
