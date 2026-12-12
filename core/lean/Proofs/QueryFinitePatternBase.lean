module
public import Proofs.ApplicationFirst
public import Specification.Ir.Query
public import Proofs.QueryStepFacts
public import Proofs.EvidenceOfPlan
public import Proofs.Order

/-! Part Fin, the patterns of the query: facts about keys with their positions forgotten
(`finPZero`). A site does not depend on the positions of the rows on its path, so neither does the
shape of a value that names units at sites; the paths of sites through a bounded number of rows are
of bounded length (`Program.Acyclic`) and of finitely many parts, so with their positions forgotten
they are finitely many. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryFinitePattern

/-! ## Forgetting positions -/

/-- A part of a key with its position forgotten. -/
def finPZ : Segment → Segment
  | .position _ => .position 0
  | s => s

/-- A key with its positions forgotten. -/
def finPZero (k : Key) : Key := k.map finPZ

theorem finPZ_label {s : Segment} {l : Nat} (h : finPZ s = .label l) : s = .label l := by
  cases s <;> simp_all [finPZ]

theorem finPZ_app {s : Segment} {n : Nat} (h : finPZ s = .application n) :
    s = .application n := by
  cases s <;> simp_all [finPZ]

theorem finPZ_pos {s : Segment} (h : finPZ s = .position 0) : ∃ j, s = .position j := by
  cases s <;> simp_all [finPZ]

theorem finPZ_kind (s : Segment) : Segment.kind (finPZ s) = Segment.kind s := by
  cases s <;> rfl

theorem finP_rows_zero (k : Key) : Key.rows (finPZero k) = Key.rows k := by
  unfold Key.rows finPZero
  rw [← List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => finPZ_kind s

theorem finP_zero_append (a b : Key) : finPZero (a ++ b) = finPZero a ++ finPZero b :=
  List.map_append

/-- A part that matches a part with its position forgotten. -/
theorem finP_seg_matches {s t : Segment} (h : Segment.Matches s t) :
    finPZ t = finPZ s ∧ t ≠ .position 0 := by
  cases s with
  | position j =>
    cases j with
    | zero =>
      obtain ⟨j', rfl, hj⟩ := h
      exact ⟨rfl, by simp; omega⟩
    | succ j =>
      have : t = .position (j + 1) := h.symm
      subst this
      exact ⟨rfl, by simp⟩
  | label l =>
    have : t = .label l := h.symm
    subst this
    exact ⟨rfl, by simp⟩
  | application n =>
    have : t = .application n := h.symm
    subst this
    exact ⟨rfl, by simp⟩

/-- A key that a key matches has the same parts but for positions, and no position `0`. -/
theorem finP_matches {p k : Key} (h : Key.Matches p k) :
    finPZero k = finPZero p ∧ Segment.position 0 ∉ k := by
  induction h with
  | nil => exact ⟨rfl, by simp⟩
  | cons hs _ ih =>
    obtain ⟨h1, h2⟩ := finP_seg_matches hs
    refine ⟨?_, ?_⟩
    · simp only [finPZero, List.map_cons] at ih ⊢
      rw [h1, ih.1]
    · simp only [List.mem_cons, not_or]
      exact ⟨fun h => h2 h.symm, ih.2⟩

/-- A key without the position `0` matches itself. -/
theorem finP_matches_self {k : Key} (h : Segment.position 0 ∉ k) : Key.Matches k k := by
  induction k with
  | nil => exact List.Forall₂.nil
  | cons s k ih =>
    refine List.Forall₂.cons ?_ (ih fun h' => h (List.mem_cons_of_mem _ h'))
    have hs : s ≠ .position 0 := fun he => h (he ▸ List.mem_cons_self)
    cases s with
    | position j =>
      cases j with
      | zero => exact absurd rfl hs
      | succ j => simp [Segment.Matches]
    | label l => simp [Segment.Matches]
    | application n => simp [Segment.Matches]

/-- A key without the position `0` matches its forgotten form. -/
theorem finP_matches_zero {k : Key} (h : Segment.position 0 ∉ k) :
    Key.Matches (finPZero k) k := by
  induction k with
  | nil => exact List.Forall₂.nil
  | cons s k ih =>
    refine List.Forall₂.cons ?_ (ih fun h' => h (List.mem_cons_of_mem _ h'))
    have hs : s ≠ .position 0 := fun he => h (he ▸ List.mem_cons_self)
    cases s with
    | position j =>
      refine ⟨j, rfl, ?_⟩
      cases j with
      | zero => exact absurd rfl hs
      | succ j => omega
    | label l => simp [finPZ, Segment.Matches]
    | application n => simp [finPZ, Segment.Matches]

/-! ## Sites do not depend on positions -/

theorem finP_map_two {l : List Segment} {a b : Segment} (h : l.map finPZ = [a, b]) :
    ∃ s₁ s₂, l = [s₁, s₂] ∧ finPZ s₁ = a ∧ finPZ s₂ = b := by
  rcases l with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, l⟩⟩⟩ <;> simp at h
  exact ⟨s₁, s₂, rfl, h.1, h.2⟩

theorem finP_map_one {l : List Segment} {a : Segment} (h : l.map finPZ = [a]) :
    ∃ s, l = [s] ∧ finPZ s = a := by
  rcases l with _ | ⟨s₁, _ | ⟨s₂, l⟩⟩ <;> simp at h
  exact ⟨s₁, rfl, h⟩

/-- A key with the same forgotten form as a site, and no position `0`, is a site of the same
definition. -/
theorem finP_site_zero {P : Program} {ev : Evidence} {x : Key} {d : Nat} (h : Site P ev x d) :
    ∀ {x' : Key}, finPZero x = finPZero x' → Segment.position 0 ∉ x' → Site P ev x' d := by
  induction h with
  | root =>
    intro x' hz _
    have : x' = [] := by simpa [finPZero, eq_comm] using hz
    subst this
    exact .root
  | @app p d n f args _ ha ih =>
    intro x' hz h0
    rw [finP_zero_append] at hz
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hz.symm
    obtain ⟨s, rfl, hs⟩ := finP_map_one h2
    rw [finPZ_app hs]
    exact .app (ih h1.symm fun h' => h0 (List.mem_append_left _ h')) ha
  | @row p d l f j D m _ hD hm hg ht _ ih =>
    intro x' hz h0
    rw [finP_zero_append] at hz
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hz.symm
    obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := finP_map_two h2
    rw [finPZ_label hs₁]
    obtain ⟨j', rfl⟩ := finPZ_pos hs₂
    have hj' : 1 ≤ j' := by
      rcases Nat.eq_zero_or_pos j' with h' | h'
      · subst h'; exact absurd (by simp) h0
      · exact h'
    exact .row (ih h1.symm fun h' => h0 (List.mem_append_left _ h')) hD hm hg ht hj'

/-- The site of a path does not depend on its positions. -/
theorem finP_site_eq (c : Ctx) {x x' : Key} (hz : finPZero x = finPZero x')
    (h0 : Segment.position 0 ∈ x ↔ Segment.position 0 ∈ x') :
    c.evidence.site x = c.evidence.site x' := by
  have key : ∀ d, Site c.prog c.evidence x d ↔ Site c.prog c.evidence x' d := by
    intro d
    constructor
    · intro hs
      exact finP_site_zero hs hz fun h => (QuerySimBasic.site_label hs).1 (h0.mpr h)
    · intro hs
      exact finP_site_zero hs hz.symm fun h => (QuerySimBasic.site_label hs).1 (h0.mp h)
  cases hx : c.evidence.site x with
  | none =>
    cases hx' : c.evidence.site x' with
    | none => rfl
    | some d =>
      have := (Ctx.sitesRight c x d).mpr ((key d).mpr ((Ctx.sitesRight c x' d).mp hx'))
      rw [hx] at this
      cases this
  | some d =>
    rw [(Ctx.sitesRight c x' d).mpr ((key d).mp ((Ctx.sitesRight c x d).mp hx))]

/-! ## Shapes -/

/-- The shape of a value depends on a request only through its program and annotations. -/
theorem finP_shape_congr {c c' : Ctx} (hp : c'.prog = c.prog) (ha : c'.ann = c.ann) {d l : Nat}
    {T : Ty} {rv : ReqVal} (h : Shape c' d l T rv) : Shape c d l T rv := by
  have hev : c'.evidence = c.evidence := by unfold Ctx.evidence; rw [hp, ha]
  induction h with
  | boolean => exact .boolean
  | number h => exact .number h
  | text h hs => exact .text h hs
  | amount h hf hu hd =>
    exact .amount h hf (by rw [← hev, ← hp]; exact hu) (by rw [← hp]; exact hd)
  | ratio h => exact .ratio h
  | range _ _ iha ihb => exact .range iha ihb
  | list hn _ ih => exact .list hn ih
  | rowsInst => exact .rowsInst
  | rowsRow => exact .rowsRow

/-- A key that a value of a shape consults is a row key on the path of a unit at a site. -/
theorem finP_rowKey_site {c : Ctx} {d l : Nat} {rv : ReqVal} {κ : Key} (h : ReqVal.RowKey rv κ) :
    ∀ {T : Ty}, Shape c d l T rv → ∃ (x : Key) (dd : Nat) (q : Key) (l' j : Nat) (rest : Key),
      c.evidence.site x = some dd ∧ x = q ++ [.label l', .position j] ++ rest ∧
        κ = q ++ [.label l'] := by
  induction h with
  | @amount n fs f q rest l' j hf hq =>
    intro T hS
    cases hS with
    | amount _ _ hu _ =>
      obtain ⟨dd, e, hs, -, -⟩ := hu f hf
      exact ⟨f.1, dd, q, l', j, rest, hs, hq, rfl⟩
  | rangeLo _ ih =>
    intro T hS
    cases hS with
    | range ha _ => exact ih ha
  | rangeHi _ ih =>
    intro T hS
    cases hS with
    | range _ hb => exact ih hb
  | item hx _ ih =>
    intro T hS
    cases hS with
    | list _ hi => exact ih (hi _ hx)

/-- A value of a shape that consults the row key `q ++ [label l']` has a twin of the same shape
that consults `q' ++ [label l']`, for every `q'` with the same forgotten form: the paths of its
units through `q` go through `q'` instead, at the same sites. -/
theorem finP_rowKey_move {c : Ctx} {d l : Nat} {q q' : Key} {l' : Nat}
    (hz : finPZero q = finPZero q') (h0 : Segment.position 0 ∉ q)
    (h0' : Segment.position 0 ∉ q') {rv : ReqVal} {κ : Key} (h : ReqVal.RowKey rv κ) :
    κ = q ++ [.label l'] → ∀ {T : Ty}, Shape c d l T rv →
      ∃ rv', Shape c d l T rv' ∧ ReqVal.RowKey rv' (q' ++ [.label l']) := by
  let φ : Key → Key := fun x => if q <+: x then q' ++ x.drop q.length else x
  have hφ : ∀ x, c.evidence.site (φ x) = c.evidence.site x := by
    intro x
    by_cases hx : q <+: x
    · have hxe : x = q ++ x.drop q.length := (List.prefix_iff_eq_append.mp hx).symm
      have hφx : φ x = q' ++ x.drop q.length := by simp [φ, hx]
      rw [hφx]
      refine (finP_site_eq c ?_ ?_).symm
      · conv_lhs => rw [hxe]
        rw [finP_zero_append, finP_zero_append, hz]
      · conv_lhs => rw [hxe]
        simp only [List.mem_append]
        constructor
        · rintro (h' | h')
          · exact absurd h' h0
          · exact Or.inr h'
        · rintro (h' | h')
          · exact absurd h' h0'
          · exact Or.inr h'
    · have hφx : φ x = x := by simp [φ, hx]
      rw [hφx]
  induction h with
  | @amount n fs f q₀ rest l₀ j hf hq =>
    intro hκ T hS
    obtain ⟨rfl, h2⟩ := List.append_inj' hκ rfl
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at h2
    subst h2
    cases hS with
    | amount hn hne hu hd =>
      let g : Key × Nat × Nat × Int → Key × Nat × Nat × Int := fun f => (φ f.1, f.2)
      refine ⟨.amount n (fs.map g), .amount hn (by simpa using hne) ?_ ?_, ?_⟩
      · intro f' hf'
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf'
        obtain ⟨dd, e, hs, he, hr⟩ := hu f₀ hf₀
        exact ⟨dd, e, by simp only [g]; rw [hφ]; exact hs, he, hr⟩
      · rw [← hd]
        unfold Program.factorsDim
        rw [List.map_map]
        rfl
      · refine .amount (f := g f) (q := q') (rest := rest) (j := j) (List.mem_map_of_mem hf) ?_
        have hpre : q₀ <+: f.1 := ⟨[.label l₀, .position j] ++ rest, by rw [hq]; simp⟩
        show (if q₀ <+: f.1 then q' ++ f.1.drop q₀.length else f.1) = _
        simp only [hpre, ↓reduceIte]
        rw [hq]
        simp
  | rangeLo _ ih =>
    intro hκ T hS
    cases hS with
    | range ha hb =>
      obtain ⟨a', ha', hk'⟩ := ih hκ ha
      exact ⟨_, .range ha' hb, .rangeLo hk'⟩
  | rangeHi _ ih =>
    intro hκ T hS
    cases hS with
    | range ha hb =>
      obtain ⟨b', hb', hk'⟩ := ih hκ hb
      exact ⟨_, .range ha hb', .rangeHi hk'⟩
  | @item items x _ hx _ ih =>
    intro hκ T hS
    cases hS with
    | list hn hi =>
      obtain ⟨x', hx', hk'⟩ := ih hκ (hi x hx)
      refine ⟨.list (x' :: items), .list hn ?_, .item List.mem_cons_self hk'⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx'
      · exact hi y hy

/-! ## The row keys of a value -/

/-- The keys that may be row keys of a value: the beginnings of the paths of its units. -/
def finPRowKeys : ReqVal → List Key
  | .amount _ fs => fs.flatMap fun f => f.1.inits
  | .range a b => finPRowKeys a ++ finPRowKeys b
  | .list items => items.attach.flatMap fun x => finPRowKeys x.1
  | _ => []
termination_by rv => rv
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem x.2; omega)

theorem finP_rowKey_mem {rv : ReqVal} {κ : Key} (h : ReqVal.RowKey rv κ) :
    κ ∈ finPRowKeys rv := by
  induction h with
  | @amount n fs f q rest l j hf hq =>
    simp only [finPRowKeys, List.mem_flatMap, List.mem_inits]
    exact ⟨f, hf, [.position j] ++ rest, by rw [hq]; simp⟩
  | rangeLo _ ih => simp [finPRowKeys, ih]
  | rangeHi _ ih => simp [finPRowKeys, ih]
  | @item items x k hx _ ih =>
    simp only [finPRowKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact ⟨x, hx, ih⟩

/-! ## Paths of sites through a bounded number of rows -/

theorem finP_rows_row (k : Key) (l j : Nat) :
    Key.rows (k ++ [.label l, .position j]) = Key.rows k + 1 := by
  simp [Key.rows, Key.rowsRev, Segment.kind]

theorem finP_rows_app (k : Key) (n : Nat) : Key.rows (k ++ [.application n]) = Key.rows k := by
  simp [Key.rows, Key.rowsRev, Segment.kind]

theorem finP_rows_label (k : Key) (l : Nat) : Key.rows (k ++ [.label l]) = Key.rows k := by
  simp [Key.rows, Key.rowsRev, Segment.kind]

theorem finP_dnum_le (P : Program) (A : Annotations) (d : Nat) :
    P.dnum A d ≤ P.definitions.length := by
  unfold Program.dnum reachCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-- The names of the applications of a program. -/
noncomputable def finPNames (P : Program) (A : Annotations) : List Nat :=
  (P.definitions.zipIdx).flatMap fun p => (p.1.rootsOf A p.2).flatMap fun r =>
    (Expr.occ 0 r.2.2 r.2.1).filterMap fun o =>
      match o.1 with
      | .apply _ n _ => some n
      | _ => none

/-- The labels of the members of a program. -/
def finPLabels (P : Program) : List Nat :=
  P.definitions.flatMap fun D => D.members.map (·.label)

/-- The application with a name in a definition, in the evidence of a plan, is an application of a
definition that the definition applies, and its name is a name of the program. -/
theorem finP_applies {P : Program} {A : Annotations} (hsh : Shaped P A) {d n : Nat}
    {l : Option Nat} {e : Expr} (h : (Evidence.ofPlan P A).application d n = some (l, e)) :
    (∃ f args, e = .apply f n args ∧ P.Applies A d f) ∧ n ∈ finPNames P A := by
  change P.application A d n = some (l, e) at h
  have hs := Program.application_at hsh h
  obtain ⟨D, hD, r, hr, -, o, ho, -, hoe, f, args, he⟩ := hs
  refine ⟨⟨f, args, he, ⟨(d, f, args, o.2.2.1, o.2.2.2), ?_, rfl, rfl⟩⟩, ?_⟩
  · unfold Program.applications
    refine List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
    refine List.mem_filterMap.mpr ⟨o, ?_, ?_⟩
    · unfold Definition.occs Definition.roots
      exact List.mem_flatMap.mpr ⟨r.2, List.mem_map_of_mem hr, ho⟩
    · simp only
      rw [hoe, he]
  · unfold finPNames
    refine List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
    refine List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨o, ho, ?_⟩⟩
    rw [hoe, he]

theorem finP_label_mem {P : Program} {d l : Nat} {D : Definition} {m : MemberDecl}
    (hD : P.definitions[d]? = some D) (hm : D.member l = some m) : l ∈ finPLabels P := by
  unfold finPLabels
  refine List.mem_flatMap.mpr ⟨D, List.mem_of_getElem? hD, ?_⟩
  unfold Definition.member at hm
  have h1 := List.mem_of_find?_eq_some hm
  have h2 := List.find?_some hm
  simp only [decide_eq_true_eq] at h2
  exact List.mem_map.mpr ⟨m, h1, h2⟩

/-- The parts of a site: labels and names of the program, and positions. -/
def finPAlpha (P : Program) (A : Annotations) (s : Segment) : Prop :=
  (∃ l ∈ finPLabels P, s = .label l) ∨ (∃ n ∈ finPNames P A, s = .application n) ∨
    ∃ j, s = .position j

/-- Sites through a bounded number of rows are short: an application lowers the number of the
definition (`Program.dnum`), a row adds two parts. -/
theorem finP_site_len {c : Ctx} {A : Annotations} (hsh : Shaped c.prog A) (hsc : Scoped c.prog A)
    (hann : c.ann = A)
    {x : Key} {d : Nat} (h : Site c.prog c.evidence x d) :
    (x.length + c.prog.dnum A d ≤
        Key.rows x * (c.prog.definitions.length + 2) + c.prog.definitions.length) ∧
      (∀ y, y <+: x →
        y.length ≤ Key.rows y * (c.prog.definitions.length + 2) + c.prog.definitions.length + 1) ∧
      ∀ s ∈ x, finPAlpha c.prog A s := by
  induction h with
  | root =>
    refine ⟨?_, ?_, by simp⟩
    · simpa [Key.rows, Key.rowsRev] using finP_dnum_le c.prog A c.prog.root
    · intro y hy
      rw [List.prefix_nil.mp hy]
      simp
  | @app p d n f args _ ha ih =>
    obtain ⟨l, hl⟩ := ha
    have hl' : (Evidence.ofPlan c.prog A).application d n = some (l, .apply f n args) := by
      rw [← hann]; exact hl
    obtain ⟨⟨f', args', he, happ⟩, hn⟩ := finP_applies (hann ▸ hsh) hl'
    simp only [Expr.apply.injEq, true_and] at he
    obtain ⟨hff, -⟩ := he
    subst hff
    have hlt := Program.dnum_lt hsc happ
    have hx : (p ++ [Segment.application n]).length + c.prog.dnum A f ≤
        Key.rows (p ++ [.application n]) * (c.prog.definitions.length + 2) +
          c.prog.definitions.length := by
      rw [finP_rows_app, List.length_append, List.length_singleton]
      omega
    refine ⟨hx, ?_, ?_⟩
    · intro y hy
      rcases List.prefix_concat_iff.mp hy with rfl | hy
      · omega
      · exact ih.2.1 y hy
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact ih.2.2 s hs
      · simp at hs; subst hs; exact Or.inr (Or.inl ⟨n, hn, rfl⟩)
  | @row p d l f j D m _ hD hm _ _ _ ih =>
    have hr := finP_dnum_le c.prog A f
    have hx : (p ++ [Segment.label l, .position j]).length + c.prog.dnum A f ≤
        Key.rows (p ++ [.label l, .position j]) * (c.prog.definitions.length + 2) +
          c.prog.definitions.length := by
      rw [finP_rows_row, List.length_append]
      simp only [List.length_cons, List.length_nil]
      have := ih.1
      rw [Nat.add_mul]
      omega
    refine ⟨hx, ?_, ?_⟩
    · intro y hy
      have hy' : y <+: (p ++ [.label l]) ++ [.position j] := by simpa using hy
      rcases List.prefix_concat_iff.mp hy' with rfl | hy'
      · have := hx; simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
        omega
      · rcases List.prefix_concat_iff.mp hy' with rfl | hy'
        · rw [finP_rows_label, List.length_append, List.length_singleton]
          have := ih.1
          omega
        · exact ih.2.1 y hy'
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact ih.2.2 s hs
      · simp at hs
        rcases hs with rfl | rfl
        · exact Or.inl ⟨l, finP_label_mem hD hm, rfl⟩
        · exact Or.inr (Or.inr ⟨j, rfl⟩)

/-! ## Finitely many short lists of finitely many parts -/

theorem finP_lists_finite {α : Type} {S : Set α} (hS : S.Finite) :
    ∀ n : Nat, {l : List α | (∀ x ∈ l, x ∈ S) ∧ l.length ≤ n}.Finite
  | 0 => by
    refine (Set.finite_singleton ([] : List α)).subset ?_
    rintro l ⟨-, hl⟩
    simp only [Set.mem_singleton_iff]
    exact List.eq_nil_of_length_eq_zero (by omega)
  | n + 1 => by
    refine ((Set.finite_singleton ([] : List α)).union
      (Set.Finite.image2 (· :: ·) hS (finP_lists_finite hS n))).subset ?_
    rintro l ⟨hm, hl⟩
    rcases l with _ | ⟨x, l⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨x, hm x List.mem_cons_self, l, ⟨fun y hy => hm y (List.mem_cons_of_mem _ hy),
        by simp at hl; omega⟩, rfl⟩

/-- The beginnings of sites through at most `N` rows, with their positions forgotten, are
finitely many. -/
theorem finP_zero_sites_finite {c : Ctx} {A : Annotations} (hsh : Shaped c.prog A)
    (hsc : Scoped c.prog A)
    (hann : c.ann = A) (N : Nat) :
    {z : Key | ∃ x d y, Site c.prog c.evidence x d ∧ y <+: x ∧ Key.rows y ≤ N ∧
      z = finPZero y}.Finite := by
  let S : Set Segment := {s | s = .position 0 ∨ (∃ l ∈ finPLabels c.prog, s = .label l) ∨
    ∃ n ∈ finPNames c.prog A, s = .application n}
  have hS : S.Finite := by
    refine (Set.finite_singleton (Segment.position 0)).union
      (((finPLabels c.prog).finite_toSet.image Segment.label).union
        ((finPNames c.prog A).finite_toSet.image Segment.application)) |>.subset ?_
    rintro s (h | ⟨l, hl, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨l, hl, rfl⟩)
    · exact Or.inr (Or.inr ⟨n, hn, rfl⟩)
  refine (finP_lists_finite hS
    (N * (c.prog.definitions.length + 2) + c.prog.definitions.length + 1)).subset ?_
  rintro z ⟨x, d, y, hs, hy, hN, rfl⟩
  obtain ⟨-, hlen, hal⟩ := finP_site_len hsh hsc hann hs
  refine ⟨?_, ?_⟩
  · intro s hs'
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs'
    rcases hal s₀ (hy.subset hs₀) with ⟨l, hl, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inr (Or.inl ⟨l, hl, rfl⟩)
    · exact Or.inr (Or.inr ⟨n, hn, rfl⟩)
    · exact Or.inl rfl
  · have := hlen y hy
    have h2 : Key.rows y * (c.prog.definitions.length + 2) ≤
        N * (c.prog.definitions.length + 2) := Nat.mul_le_mul_right _ hN
    simp only [finPZero, List.length_map]
    omega

end QueryFinitePattern

end Lemma.Ir
