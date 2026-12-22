module
public import Proofs.Query.RustSearchTotalRest
public import Proofs.Query.RustSearchFold
public import Proofs.Query.MetMemo

/-! The extension: a memo `N` (the memo of a node of the search)
is extended at every place it has not by an outcome that the rule of the place gives from any memo
reading nothing (`fill`), or else by a violation. Over the extension, a place of the families that
`search` steps (`SearchFam`) has a step, and its outcome is of bounded dimension, when `N`
is typed, gives literals their numbers, holds positive sizes and values of bounded dimension, and
holds at the places of the walk to an instance what their rules give (`WalkN`). -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical Lemma.Link

variable {w : Late.World} {A : Annotations}

/-! ## The extension -/

/-- The outcome the extension gives a place: one of `StepFree`, else a violation. -/
noncomputable def fill (c : Ctx) (ρ : Place) : Outcome :=
  if h : ∃ o, StepFree c ρ o then Classical.choose h else c.raise ρ.frame .present

/-- `N`, and `fill` at every other place. -/
noncomputable def extend (c : Ctx) (N : Memo) : Memo := fun ρ =>
  match N ρ with
  | some o => some o
  | none => some (fill c ρ)

theorem extend_total (c : Ctx) (N : Memo) : Total (extend c N) := by
  intro ρ
  unfold extend
  cases N ρ <;> exact ⟨_, rfl⟩

theorem extend_of (c : Ctx) {N : Memo} {ρ : Place} {o : Outcome} (h : N ρ = some o) :
    extend c N ρ = some o := by
  simp [extend, h]

theorem extend_cases (c : Ctx) (N : Memo) {ρ : Place} {o : Outcome} (h : extend c N ρ = some o) :
    N ρ = some o ∨ (N ρ = none ∧ o = fill c ρ) := by
  unfold extend at h
  cases hN : N ρ with
  | some o' => rw [hN] at h; cases h; exact Or.inl rfl
  | none => rw [hN] at h; cases h; exact Or.inr ⟨rfl, rfl⟩

theorem fill_cases (c : Ctx) (ρ : Place) :
    StepFree c ρ (fill c ρ) ∨ fill c ρ = c.raise ρ.frame .present := by
  unfold fill
  split
  · next h => exact Or.inl (Classical.choose_spec h)
  · exact Or.inr rfl

theorem fill_of (c : Ctx) {ρ : Place} {o : Outcome} (h : StepFree c ρ o) : StepFree c ρ (fill c ρ) := by
  have he : ∃ o, StepFree c ρ o := ⟨o, h⟩
  unfold fill
  split
  · next h' => exact Classical.choose_spec h'
  · exact absurd he ‹_›

theorem raise_present_dim (c : Ctx) (Φ : Frame) : (c.raise Φ .present).DimBounded := by
  simp [Ctx.raise, Outcome.DimBounded]

theorem fill_dim (c : Ctx) (ρ : Place) : (fill c ρ).DimBounded := by
  rcases fill_cases c ρ with h | h
  · exact h.2.1
  · rw [h]; exact raise_present_dim c ρ.frame

/-- A value that is not rigid is of bounded dimension (an amount is rigid). -/
theorem dim_of_not_rigid {v : Value} (h : ¬ v.Rigid) : v.DimBounded := by
  cases v with
  | amt q m =>
    exfalso
    apply h
    exact Value.Rigid.scalar (by cases m <;> simp [view])
  | _ => simp [Value.DimBounded]

/-- A value typed at a well-typed place that is no size is of bounded dimension. -/
theorem dim_of_outAll (H : Hyp w A) {ρ : Place} {v : Value} (hv : OutAll w A ρ v) {d : Nat}
    {Γ : Scope} {a : Ann} (hP : PlaceTyW w.ctx.prog A ρ d Γ a)
    (hs : ¬ ρ.expr.IsSizeOf) : v.DimBounded := by
  obtain ⟨T, hT⟩ := infra.occTyped w.ctx A d Γ ρ.expr a H.setup hP.1 hs
  exact valTyW_dimBounded (hv d Γ a hP T hT) (typed_wf H hP hT)

/-- What a rule gives from every memo reading nothing is typed. -/
theorem stepFree_typed (H : Hyp w A) {ρ : Place} {v : Value} (h : StepFree w.ctx ρ (.val v)) :
    OutAll w A ρ v := by
  have hs := h.2.2 (fun _ => none)
  by_cases hr : v.Rigid
  · exact rigidStepTS H _ ρ [] v hs h.1 hr (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
  · intro d Γ a hP T hT
    exact (step_ok H hs h.1 (by simp)).2 v rfl hr d Γ a hP T hT

/-- The extension at a place it fills is typed. -/
theorem fill_typed (H : Hyp w A) {ρ : Place} {v : Value} (h : fill w.ctx ρ = .val v) :
    OutAll w A ρ v := by
  rcases fill_cases w.ctx ρ with hf | hf
  · rw [h] at hf; exact stepFree_typed H hf
  · rw [h] at hf; simp [Ctx.raise] at hf

theorem fill_lit (c : Ctx) (Φ : Frame) (q : ℚ) : fill c ⟨Φ, .number q⟩ = .val (.num q) := by
  have hs : StepFree c ⟨Φ, .number q⟩ (.val (.num q)) :=
    ⟨(by rintro ⟨k, hk, -⟩; cases hk), (by simp [Outcome.DimBounded, Value.DimBounded]),
      fun _ => Step.number⟩
  have h := (fill_of c hs).2.2 (fun _ => none)
  revert h
  generalize fill c ⟨Φ, .number q⟩ = o
  intro h
  cases h
  rfl

theorem fill_size (c : Ctx) (Φ : Frame) (m u : Nat) :
    fill c ⟨Φ, .sizeOf m u⟩ = c.raise Φ .present := by
  rcases fill_cases c ⟨Φ, .sizeOf m u⟩ with h | h
  · have := h.2.2 (fun _ => none)
    revert this
    generalize fill c ⟨Φ, .sizeOf m u⟩ = o
    intro h'
    cases h'
  · exact h

/-! ## What the extension keeps -/

/-- The places of the walk to an instance at a path (`WalkRules`): an application, and a `given`
of a member that no argument binds, that the request gives rows (of a type of rows) or that has no
request value and no fallback. -/
def WalkPlace (c : Ctx) (ρ : Place) : Prop :=
  (∃ f n args, ρ.expr = .apply f n args) ∨
    ∃ l fb, ρ.expr = .given l fb ∧ ρ.frame.instance.argument l = none ∧
      ((∃ k, c.req (ρ.frame.instance.path ++ [.label l]) = some (.rows k)) ∨
        (c.req (ρ.frame.instance.path ++ [.label l]) = none ∧ fb = none)) ∧
      ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[ρ.frame.instance.definition]? = some D ∧
        D.member l = some m ∧ m.expr = .given l fb ∧
        ((∃ k, c.req (ρ.frame.instance.path ++ [.label l]) = some (.rows k)) →
          ∃ dd, m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))

/-- A memo holds at the places of the walk what their rules give from every memo, reading nothing. -/
def WalkN (c : Ctx) (N : Memo) : Prop :=
  ∀ ρ o, N ρ = some o → WalkPlace c ρ → ∀ M, Step c M ρ [] o

theorem shape_rows {c : Ctx} {d l k : Nat} {T : Ty} (h : Shape c d l T (.rows k)) :
    (∃ dd, T = .list (.inst {dd})) ∨ ∃ dd, T = .list (.row dd) := by
  generalize hr : ReqVal.rows k = rv at h
  cases h <;> cases hr
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- At a place of the walk, the rule gives an outcome from every memo, reading nothing. -/
theorem walkPlace_free {c : Ctx} {ρ : Place} (h : WalkPlace c ρ) : ∃ o, StepFree c ρ o := by
  obtain ⟨Φ, e⟩ := ρ
  rcases h with ⟨f, n, args, he⟩ | ⟨l, fb, he, hb, hr, D, m, hD, hm, -, -⟩
  · simp only at he
    subst he
    exact ⟨_, (by rintro ⟨k, hk, -⟩; cases hk), (by simp [Outcome.DimBounded, Value.DimBounded]),
      fun _ => Step.apply⟩
  · simp only at he hb hr hD
    subst he
    have hne : ¬ Place.IsElement ⟨Φ, .given l fb⟩ := by rintro ⟨k, hk, -⟩; cases hk
    rcases hr with ⟨k, hk⟩ | ⟨hr, rfl⟩
    · by_cases hsh : Shape c Φ.instance.definition l m.ty (.rows k)
      · rcases shape_rows hsh with ⟨dd, hT⟩ | ⟨dd, hT⟩
        · exact ⟨_, hne, (by simp [Outcome.DimBounded, Value.DimBounded]),
            fun _ => Step.givenSupplied hb hD hm hk (hT ▸ ReadsSup.rowsInst (dd := dd) rfl)⟩
        · exact ⟨_, hne, (by simp [Outcome.DimBounded, Value.DimBounded]),
            fun _ => Step.givenSupplied hb hD hm hk (hT ▸ ReadsSup.rowsRow (dd := dd))⟩
      · exact ⟨_, hne, by simp [Ctx.raise, Outcome.DimBounded],
          fun _ => Step.givenSupplied hb hD hm hk (ReadsSup.wrong hsh)⟩
    · exact ⟨_, hne, raise_present_dim _ _, fun _ => Step.givenPresent hb hr⟩

/-- The extension of a memo that holds at the places of the walk what their rules give keeps the walk
(`WalkRules`). -/
theorem walkRules_extend (c : Ctx) {N : Memo} (hN : WalkN c N) : WalkRules c (extend c N) := by
  have key : ∀ ρ o, extend c N ρ = some o → WalkPlace c ρ → ∃ rs, Step c (extend c N) ρ rs o := by
    intro ρ o ho hw
    rcases extend_cases c N ho with h | ⟨-, rfl⟩
    · exact ⟨[], hN ρ o h hw _⟩
    · obtain ⟨o', ho'⟩ := walkPlace_free hw
      exact ⟨[], (fill_of c ho').2.2 _⟩
  refine ⟨fun Φ f n args o ho => key _ o ho (Or.inl ⟨f, n, args, rfl⟩), ?_⟩
  intro Φ l fb o ho hb hr hm
  exact key _ o ho (Or.inr ⟨l, fb, rfl, hb, hr, hm⟩)

/-! ## What the extension is -/

/-- A memo whose values at places that are no size are of bounded dimension. -/
def DimMemo (M : Memo) : Prop := ∀ ρ v, M ρ = some (.val v) → ¬ ρ.expr.IsSizeOf → v.DimBounded

/-- What a memo of a node needs for the step over its extension: values of bounded dimension, the
numbers of literals, positive sizes, and at the places of the walk what their rules give. -/
structure NodeOk (c : Ctx) (N : Memo) : Prop where
  dim : DimMemo N
  lit : LitMemo N
  size : SizeMemo N
  walk : WalkN c N

theorem dim_ext {c : Ctx} {N : Memo} (h : DimMemo N) : DimMemo (extend c N) := by
  intro ρ v hv hs
  rcases extend_cases c N hv with h' | ⟨-, h'⟩
  · exact h ρ v h' hs
  · have := fill_dim c ρ
    rw [← h'] at this
    exact this

theorem NodeOk.lit_ext {c : Ctx} {N : Memo} (h : NodeOk c N) : LitMemo (extend c N) := by
  intro Φ q o ho
  rcases extend_cases c N ho with h' | ⟨-, rfl⟩
  · exact h.lit Φ q o h'
  · exact fill_lit c Φ q

theorem NodeOk.size_ext {c : Ctx} {N : Memo} (h : NodeOk c N) : SizeMemo (extend c N) := by
  intro Φ m u v hv
  rcases extend_cases c N hv with h' | ⟨-, h'⟩
  · exact h.size Φ m u v h'
  · rw [fill_size] at h'
    simp [Ctx.raise] at h'

/-- The extension is typed where `N` is (`hty`, at the places `Q`). -/
theorem extend_typed (H : Hyp w A) {N : Memo} {Q : Place → Prop}
    (hty : ∀ ρ v, N ρ = some (.val v) → Q ρ → OutAll w A ρ v) :
    ∀ ρ v, extend w.ctx N ρ = some (.val v) → Q ρ → OutAll w A ρ v := by
  intro ρ v hv hq
  rcases extend_cases w.ctx N hv with h' | ⟨-, h'⟩
  · exact hty ρ v h' hq
  · exact fill_typed H h'.symm

theorem memoTyW_of_outAll {M : Memo} (h : ∀ ρ v, M ρ = some (.val v) → OutAll w A ρ v) :
    MemoTyW w.ctx.prog A M :=
  fun ρ v hv d Γ a hP T hT => h ρ v hv d Γ a hP T hT

/-! ## The step over the extension -/

/-- A step whose outcome, a value, is typed when rigid, is of bounded dimension. -/
theorem step_dim (H : Hyp w A) {M : Memo} (hM : MemoTyW w.ctx.prog A M) (hlit : LitMemo M)
    {π : Place} {rs : List Place} {o : Outcome} (h : Step w.ctx M π rs o) (hel : ¬ π.IsElement)
    {d : Nat} {Γ : Scope} {a : Ann} (hP : PlaceTyW w.ctx.prog A π d Γ a)
    (hs : ¬ π.expr.IsSizeOf) : o.DimBounded := by
  cases o with
  | violation => simp [Outcome.DimBounded]
  | val v =>
    by_cases hr : v.Rigid
    · exact dim_of_outAll H (rigidStepTS H M π rs v h hel hr hM hlit) hP hs
    · exact dim_of_not_rigid hr

/-- The families of the places that `search` steps: those of `abstract_step` (`Searched`) and `map`
(`body_operator` of `astep/lists.rs`), the folded makers (`Folded`), `first` and `last` (`end`
of `astep/lists.rs`), `lookup` (`lookup` of `astep/lists.rs`), and `unique` and `index` (`keyed` of
`astep/lists.rs`). -/
def SearchFam (e : Expr) : Prop :=
  (AbsStep.Searched e ∨ ∃ l b, e = .map l b) ∨ AbsStep.Folded e ∨ (∃ l, e = .first l) ∨
    (∃ l, e = .last l) ∨ (∃ t ks, e = .lookup t ks) ∨ (∃ l, e = .unique l ∨ e = .index l) ∨
    ∃ l b, e = .filter l b ∨ (∃ dir, e = .sort l b dir) ∨ (∃ ty, e = .sum l b ty) ∨ e = .product l b

/-- **The step over the extension**, for the families that `search` steps but `choose` and the size
of a unit: a typed memo `N` of a node (`NodeOk`) has an extension with a step at a well-typed place,
of bounded dimension. -/
theorem ext_step (H : Hyp w A) {N : Memo} (hN : NodeOk w.ctx N)
    (hty : ∀ ρ v, N ρ = some (.val v) → OutAll w A ρ v) {π : Place} {d : Nat} {Γ : Scope}
    {a : Ann} (hP : PlaceTyW w.ctx.prog A π d Γ a) (hel : ¬ π.IsElement)
    (hfam : SearchFam π.expr)
    (hc : ∀ dd bs ty, π.expr ≠ .choose dd bs ty) (hs : ¬ π.expr.IsSizeOf) :
    ∃ rs o, Step w.ctx (extend w.ctx N) π rs o ∧ o.DimBounded := by
  have htot := extend_total w.ctx N
  have hM : MemoTyW w.ctx.prog A (extend w.ctx N) :=
    memoTyW_of_outAll fun ρ v hv => extend_typed (Q := fun _ => True) H
      (fun ρ v hv _ => hty ρ v hv) ρ v hv trivial
  have hlit := hN.lit_ext
  have hsize := hN.size_ext
  have hW := walkRules_extend w.ctx hN.walk
  suffices hex : ∃ rs o, Step w.ctx (extend w.ctx N) π rs o by
    obtain ⟨rs, o, h⟩ := hex
    exact ⟨rs, o, h, step_dim H hM hlit h hel hP hs⟩
  obtain ⟨Φ, e⟩ := π
  cases e with
  | boolean => exact total_leaf htot trivial
  | number => exact total_leaf htot trivial
  | text => exact total_leaf htot trivial
  | self => exact total_leaf htot trivial
  | list => exact total_leaf htot trivial
  | violate => exact total_leaf htot trivial
  | «name» => exact total_read H htot hM hP trivial
  | binder => exact total_read H htot hM hP trivial
  | project => exact total_read H htot hM hP trivial
  | apply => exact total_apply trivial
  | given => exact total_given H htot hsize hW hP
  | unit => exact total_unit H htot hM hsize hP trivial
  | prim => exact total_prim H htot hM hlit hP trivial
  | range => exact total_prim H htot hM hlit hP trivial
  | isVeto => exact total_prim H htot hM hlit hP trivial
  | lower => exact total_prim H htot hM hlit hP trivial
  | upper => exact total_prim H htot hM hlit hP trivial
  | member => exact total_prim H htot hM hlit hP trivial
  | and => exact total_andOr htot (Or.inl ⟨_, rfl⟩)
  | or => exact total_andOr htot (Or.inr ⟨_, rfl⟩)
  | append => exact total_append H htot hM hP
  | top => exact total_top H htot hM hP
  | choose => exact absurd rfl (hc _ _ _)
  | sizeOf => exact absurd trivial hs
  | first => exact total_end H htot hM hP (Or.inl ⟨_, rfl⟩)
  | last => exact total_end H htot hM hP (Or.inr ⟨_, rfl⟩)
  | map =>
    obtain ⟨rs, o, h, -⟩ := stepG_iter (worldReads H htot hM (fun _ _ he => by cases he)
      (fun _ he => by cases he) hP hs) trivial
    exact ⟨rs, o, h⟩
  | filter | sort =>
    obtain ⟨rs, o, h, -⟩ := stepG_iter (worldReads H htot hM (fun _ _ he => by cases he)
      (fun _ he => by cases he) hP hs) trivial
    exact ⟨rs, o, h⟩
  | sum | product =>
    obtain ⟨rs, o, h, -⟩ := stepG_fold (worldReads H htot hM (fun _ _ he => by cases he)
      (fun _ he => by cases he) hP hs) trivial
    exact ⟨rs, o, h⟩
  | lookup =>
    obtain ⟨rs, o, h, -⟩ := ProgressKeyed.stepG_lookup (worldReads H htot hM
      (fun _ _ he => by cases he) (fun _ he => by cases he) hP hs)
    exact ⟨rs, o, h⟩
  | unique => exact total_keyed H htot hM (Or.inl rfl) hP
  | index => exact total_keyed H htot hM (Or.inr rfl) hP
  | _ => simp [SearchFam, AbsStep.Searched, AbsStep.Folded] at hfam

/-- **The step of `choose` over the extension**: `N` holds booleans at the conditions (`hB`) and
values of bounded dimension (`hdim`). -/
theorem ext_step_choose (H : Hyp w A) {N : Memo} (hdim : DimMemo N) {Φ : Frame} {dd : Expr}
    {bs : List (Expr × Expr)} {ty : Ty} {d : Nat} {Γ : Scope} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .choose dd bs ty⟩ d Γ a)
    (hB : ∀ b ∈ bs, ∀ v, N ⟨Φ, b.1⟩ = some (.val v) → ∃ x : Bool, v = .bool x) :
    ∃ rs o, Step w.ctx (extend w.ctx N) ⟨Φ, .choose dd bs ty⟩ rs o ∧ o.DimBounded := by
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | choose htd hc hbb hw =>
  have hB' : ∀ b ∈ bs, ∀ v, extend w.ctx N ⟨Φ, b.1⟩ = some (.val v) → ∃ x : Bool, v = .bool x := by
    intro b hb v hv
    rcases extend_cases w.ctx N hv with h' | ⟨-, h'⟩
    · exact hB b hb v h'
    · have hp : b.1 ∈ (Expr.choose dd bs ty).parts := by
        simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨b, hb, Or.inl rfl⟩
      obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (by simp [Expr.IsGiven]) hp
      have h := valTyW_ofElem (fill_typed H h'.symm d Γ pa ⟨hpa, hP.2⟩ _ (hc b hb))
        (by simp [Elem.NoInstance])
      cases v <;> simp [Value.OfElem] at h
      exact ⟨_, rfl⟩
  obtain ⟨rs, o, h⟩ := total_choose (w := w) (ty := ty) (extend_total w.ctx N) hB'
  refine ⟨rs, o, h, ?_⟩
  cases h with
  | choose hC =>
    cases o with
    | violation => simp [Outcome.DimBounded]
    | val v =>
      rcases chooses_out hC with hnv | ⟨x, -, hx, hxe⟩
      · exact absurd rfl (hnv v)
      · refine dim_ext hdim _ v hx ?_
        rcases hxe with rfl | ⟨c', hc'⟩
        · exact htd.not_sizeOf
        · exact (hbb _ (List.mem_reverse.mp hc')).not_sizeOf

/-- **The step of `and` and `or` over the extension**: nothing asked of `N`. -/
theorem ext_step_andOr {N : Memo} {Φ : Frame} {e : Expr}
    (he : (∃ es, e = .and es) ∨ ∃ es, e = .or es) :
    ∃ rs o, Step w.ctx (extend w.ctx N) ⟨Φ, e⟩ rs o ∧ o.DimBounded := by
  obtain ⟨rs, o, h⟩ := total_andOr (w := w) (extend_total w.ctx N) he
  refine ⟨rs, o, h, ?_⟩
  cases o with
  | violation => simp [Outcome.DimBounded]
  | val v =>
    rcases he with ⟨es, rfl⟩ | ⟨es, rfl⟩
    · cases h with
      | «and» _ ho => obtain ⟨x, rfl⟩ := junction_val ho; simp [Outcome.DimBounded, Value.DimBounded]
    · cases h with
      | «or» _ ho => obtain ⟨x, rfl⟩ := junction_val ho; simp [Outcome.DimBounded, Value.DimBounded]

theorem numOf_of_sizeTyW {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {m : Nat}
    (h : ValTyW P A Φ v (P.sizeTy m)) : ∃ q, numOf v = some q := by
  unfold Program.sizeTy at h
  split at h
  · cases h with
    | scalar h =>
      cases v <;> simp only [Value.OfElem] at h
      rename_i q m'
      exact ⟨q, rfl⟩
  · cases h with
    | scalar h =>
      cases v <;> simp only [Value.OfElem] at h
      rename_i q
      exact ⟨q, rfl⟩

/-- **The step of the size of a unit over the extension**: in the frame of sizes of a well-typed
instance whose table has the unit, `N` typed. -/
theorem ext_step_sizeOf (H : Hyp w A) {N : Memo} (hN : NodeOk w.ctx N)
    (hty : ∀ ρ v, N ρ = some (.val v) → OutAll w A ρ v) {j : Instance} {m u : Nat}
    (hj : InstTyW w.ctx.prog A j)
    (hsz : ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[j.definition]? = some D ∧
      D.size m u = some e) :
    ∃ rs o, Step w.ctx (extend w.ctx N) ⟨j.sizeFrame, .sizeOf m u⟩ rs o ∧ o.DimBounded := by
  have hty' := extend_typed (Q := fun _ => True) H (fun ρ v hv _ => hty ρ v hv)
  obtain ⟨D, e, hD, he⟩ := hsz
  have hnum : ∀ v, extend w.ctx N ⟨j.sizeFrame, e⟩ = some (.val v) → ∃ q, numOf v = some q := by
    intro v hv
    obtain ⟨t, r, ht, hr, hm, hu, rfl⟩ := Definition.size_spec he
    subst hm hu
    have hocc : Occ w.ctx.prog A j.definition ⟨j.definition, []⟩ r.size
        (A.size j.definition t.measure r.name) := Occ.size hD ht hr
    have hT := ((H.setup.planned.htyped.2.2 _ D hD).2.2 t ht r hr).1
    exact numOf_of_sizeTyW (hty' _ v hv trivial _ _ _ ⟨hocc, frameW_size hj⟩ _ hT)
  have hTe : ¬ (Place.expr ⟨j.sizeFrame, e⟩).IsSizeOf := by
    obtain ⟨t, r, ht, hr, hm, hu, rfl⟩ := Definition.size_spec he
    exact ((H.setup.planned.htyped.2.2 _ D hD).2.2 t ht r hr).1.not_sizeOf
  obtain ⟨rs, o, h⟩ := total_sizeOf (extend_total w.ctx N) ⟨D, e, hD, he⟩
    fun D' e' hD' he' v hv => by
      rw [hD] at hD'
      cases hD'
      rw [he] at he'
      cases he'
      exact hnum v hv
  refine ⟨rs, o, h, ?_⟩
  cases h with
  | @sizeOf _ _ _ D' _ oe _ _ hD' he' hoe ho =>
  obtain rfl : D' = D := Option.some.inj (hD'.symm.trans hD)
  rw [he] at he'
  cases he'
  cases oe with
  | violation => simp [sizeOut] at ho; subst ho; simp [Outcome.DimBounded]
  | val v =>
    simp only [sizeOut] at ho
    split at ho
    · split at ho
      · cases ho; simp [Ctx.raise, Outcome.DimBounded]
      · cases ho; exact dim_ext hN.dim _ v hoe hTe
    · cases ho

end Lemma.Ir.QueryDepthW.TS
