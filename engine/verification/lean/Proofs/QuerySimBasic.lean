module
public import Proofs.QuerySimDefs

/-! Basic facts of the simulation of one world in another: keys that the target
may generalize, the relations of values, thunks, instances, frames and outcomes, outcomes covered at
a target place, and the worlds and the keys they agree on. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Keys -/

namespace QuerySimBasic

/-- A key matches one part by part: the last part of the key splits off. -/
theorem matches_snoc_inv {p k : Key} {s : Segment} (h : Key.Matches (p ++ [s]) k) :
    ∃ k₀ x, k = k₀ ++ [x] ∧ Key.Matches p k₀ ∧ Segment.Matches s x := by
  induction p generalizing k with
  | nil =>
    cases h with
    | cons hs hr =>
      cases hr
      exact ⟨[], _, rfl, List.Forall₂.nil, hs⟩
  | cons a p ih =>
    cases h with
    | cons ha hr =>
      obtain ⟨k₀, x, rfl, hk, hx⟩ := ih hr
      exact ⟨_ :: k₀, x, rfl, List.Forall₂.cons ha hk, hx⟩

theorem matches_snoc {p k : Key} {s x : Segment} (h : Key.Matches p k)
    (hs : Segment.Matches s x) : Key.Matches (p ++ [s]) (k ++ [x]) := by
  induction h with
  | nil => exact List.Forall₂.cons hs List.Forall₂.nil
  | cons ha _ ih => exact List.Forall₂.cons ha ih

theorem zero_matches {j : Nat} (hj : 1 ≤ j) : Segment.Matches (.position 0) (.position j) :=
  ⟨j, rfl, hj⟩

theorem eq_of_matches_pos {j : Nat} {x : Segment} (hj : 1 ≤ j)
    (h : Segment.Matches (.position j) x) : x = .position j :=
  Segment.eq_of_matches (by intro he; cases he; omega) h

/-- The positions of a key follow labels, as a decomposition. -/
def LabelsBefore (k : Key) : Prop :=
  ∀ q s j rest, k = q ++ [s, .position j] ++ rest → ∃ l, s = .label l

theorem labelsBefore_of_idx {k : Key} (h : LabelIdx k) : LabelsBefore k := by
  intro q s j rest hk
  have h1 : k[q.length + 1]? = some (Segment.position j) := by
    rw [hk]; simp
  have h2 : k[q.length]? = some s := by rw [hk]; simp
  obtain ⟨l, hl⟩ := h q.length j h1
  rw [h2] at hl
  exact ⟨l, Option.some.inj hl⟩

theorem labelsBefore_prefix {p x : Key} (h : LabelsBefore (p ++ x)) : LabelsBefore p := by
  intro q s j rest hp
  exact h q s j (rest ++ x) (by rw [hp]; simp)

/-- A key whose rows are given and whose positions follow labels is not generalized. -/
theorem gen_eq_aux {w : World} {κ κ' : Key} (h : Key.Gen w κ κ') :
    (∀ q l j rest, κ = q ++ [.label l, .position j] ++ rest →
      w.ctx.req (q ++ [.label l]) ≠ none) →
    LabelsBefore κ → κ' = κ := by
  induction h with
  | nil => intro _ _; rfl
  | @same p p' s _ ih =>
    intro hrow hs
    rw [ih (fun q l j rest e => hrow q l j (rest ++ [s]) (by rw [e]; simp))
      (labelsBefore_prefix hs)]
  | @row p l j _ _ hn =>
    intro hrow _
    exact absurd hn (hrow p l j [] (by simp))
  | @elem p p' s s' j _ hs' _ _ =>
    intro _ hs
    obtain ⟨l, rfl⟩ := hs p s j [] (by simp)
    rcases hs' with ⟨n, hn⟩ | ⟨k, hk⟩
    · cases hn
    · cases hk

end QuerySimBasic

open QuerySimBasic

theorem Key.Gen.refl (w : World) (κ : Key) : Key.Gen w κ κ := by
  induction κ using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton p s ih => exact .same ih

/-- A part of the path of a site that ends at a position is the path of a site. -/
theorem Site.prefix_pos {P : Program} {ev : Evidence} {q : Key} {d : Nat} (h : Site P ev q d) :
    ∀ (a : Key) (j : Nat) (rest : Key), q = a ++ [.position j] ++ rest →
      ∃ d', Site P ev (a ++ [.position j]) d' := by
  induction h with
  | root => intro a j rest e; simp at e
  | @app p d n f args hs ha ih =>
    intro a j rest e
    rcases List.eq_nil_or_concat rest with rfl | ⟨r0, x, rfl⟩
    · rw [List.append_nil] at e
      have := (List.append_inj' e rfl).2
      simp at this
    · have e' : p ++ [.application n] = (a ++ [.position j] ++ r0) ++ [x] := by simpa using e
      exact ih a j r0 (List.append_inj' e' rfl).1
  | @row p d l f j' D m hs hD hm hg ht hj ih =>
    intro a j rest e
    rcases List.eq_nil_or_concat rest with rfl | ⟨r0, x, rfl⟩
    · rw [List.append_nil] at e
      rw [← e]
      exact ⟨f, .row hs hD hm hg ht hj⟩
    rcases List.eq_nil_or_concat r0 with rfl | ⟨r1, y, rfl⟩
    · have e' : (p ++ [.label l]) ++ [.position j'] = (a ++ [.position j]) ++ [x] := by
        simpa using e
      have := (List.append_inj' (List.append_inj' e' rfl).1 rfl).2
      simp at this
    · have e' : p ++ [.label l, .position j'] = (a ++ [.position j] ++ r1) ++ [y, x] := by
        simpa using e
      exact ih a j r1 (List.append_inj' e' rfl).1

theorem Ctx.RowsSited.init {c : Ctx} {k x : Key} (h : c.RowsSited (k ++ x)) : c.RowsSited k :=
  fun a l j rest e => h a l j (rest ++ x) (by rw [e]; simp)

theorem Ctx.RowsSited.congr {c c' : Ctx} {k : Key} (h : c'.evidence = c.evidence)
    (hk : c'.RowsSited k) : c.RowsSited k :=
  fun a l j rest e => h ▸ hk a l j rest e

/-- Every row on the key of a member of a site is on the path of a site. -/
theorem Ctx.rowsSited_of_site {c : Ctx} {sp : Key} {d : Nat} (hs : c.evidence.site sp = some d)
    (l : Nat) : c.RowsSited (sp ++ [.label l]) := by
  intro a l' j rest e
  rcases List.eq_nil_or_concat rest with rfl | ⟨r0, x, rfl⟩
  · rw [List.append_nil] at e
    have e' : sp ++ [Segment.label l] = (a ++ [.label l']) ++ [.position j] := by simpa using e
    have := (List.append_inj' e' rfl).2
    simp at this
  · have e' : sp ++ [Segment.label l] = (a ++ [.label l'] ++ [.position j] ++ r0) ++ [x] := by
      simpa using e
    obtain ⟨d', hd'⟩ := ((Ctx.sitesRight c _ _).mp hs).prefix_pos (a ++ [.label l']) j r0
      (List.append_inj' e' rfl).1
    exact ⟨d', (Ctx.sitesRight c _ _).mpr (by simpa using hd')⟩

/-- Every row on a key of a member that a request can supply is on the path of a site. -/
theorem Evidence.KeyOf.rowsSited {c : Ctx} {k : Key} (h : c.evidence.KeyOf c.prog k) :
    c.RowsSited k := by
  obtain ⟨p, l, d, D, m, rfl, hs, -⟩ := h
  exact Ctx.rowsSited_of_site hs l

/-- Every row on a key of a member with a fallback is on the path of a site. -/
theorem Evidence.KeyOfFallback.rowsSited {c : Ctx} {k : Key}
    (h : c.evidence.KeyOfFallback c.prog k) : c.RowsSited k := by
  obtain ⟨p, l, d, D, m, e, rfl, hs, -⟩ := h
  exact Ctx.rowsSited_of_site hs l

/-- In a world whose requests give no rows, a key that a key may become matches every key that the
key matches and whose rows are on paths of sites: a row that becomes the row that a request may yet
give is on a path that stands for the path of no site. -/
theorem Key.Gen.matches {w : World} (hw : ¬ w.Rows) {κ κ' k : Key} (hg : Key.Gen w κ κ')
    (hm : Key.Matches κ k) (hk : w.ctx.RowsSited k) : Key.Matches κ' k := by
  induction hg generalizing k with
  | nil => exact hm
  | same _ ih =>
    obtain ⟨k₀, x, rfl, hk₀, hx⟩ := matches_snoc_inv hm
    exact matches_snoc (ih hk₀ hk.init) hx
  | @row p l j hj hns _ =>
    exfalso
    have hm' := hm
    rw [show p ++ [Segment.label l, Segment.position j] = p ++ [.label l] ++ [.position j] by
      simp] at hm'
    obtain ⟨k₁, y, rfl, hk₁, hy⟩ := matches_snoc_inv hm'
    obtain ⟨k₀, x, rfl, -, hx⟩ := matches_snoc_inv hk₁
    rw [eq_of_matches_pos hj hy, Segment.eq_of_matches (by simp) hx] at hk hm
    obtain ⟨d, hd⟩ := hk k₀ l j [] (by simp)
    exact hns hw _ d (by simpa using hm) hd
  | @elem p p' s s' j _ _ hj ih =>
    rw [show p ++ [s, Segment.position j] = p ++ [s] ++ [.position j] by simp] at hm
    rw [show p' ++ [s', Segment.position 0] = p' ++ [s'] ++ [.position 0] by simp]
    obtain ⟨k₁, y, rfl, hk₁, hy⟩ := matches_snoc_inv hm
    rw [eq_of_matches_pos hj hy]
    exact matches_snoc (ih hk₁ hk.init) (zero_matches hj)

theorem Key.Gen.append_label {w : World} {p p' : Key} (h : Key.Gen w p p') (l : Nat) :
    Key.Gen w (p ++ [.label l]) (p' ++ [.label l]) :=
  .same h

theorem Evidence.KeyOf.label_before {c : Ctx} {k : Key} (h : c.evidence.KeyOf c.prog k) :
    ∀ q s j rest, k = q ++ [s, .position j] ++ rest → ∃ l, s = .label l := by
  obtain ⟨p, l, d, rfl, hs⟩ := keyOf_site h
  exact labelsBefore_of_idx (labelIdx_app (site_label hs).2 _ (fun j => by simp))

/-- A key with a supplied key below it is not generalized. -/
theorem Key.Gen.eq_of_req {w : World} (hI : w.ctx.Intake) {κ κ' rest : Key}
    (h : Key.Gen w κ κ') (hr : w.ctx.req (κ ++ rest) ≠ none) : κ' = κ := by
  refine gen_eq_aux h ?_ ?_
  · intro q l j r e
    obtain ⟨n, hn, -⟩ := hI.made (κ ++ rest) hr q l j (r ++ rest) (by rw [e]; simp)
    rw [hn]; simp
  · intro q s j r e
    exact Evidence.KeyOf.label_before (hI.legal _ hr) q s j (r ++ rest) (by rw [e]; simp)

/-- A path that the request makes, every position of which follows a label, is not generalized. -/
theorem Key.Gen.eq_of_made {w : World} {q q' : Key} (h : Key.Gen w q q') (hm : w.ctx.PathMade q)
    (hs : ∀ q₀ s j rest, q = q₀ ++ [s, .position j] ++ rest → ∃ l, s = .label l) : q' = q := by
  refine gen_eq_aux h ?_ hs
  intro q₀ l j r e
  obtain ⟨n, hn, -⟩ := hm q₀ l j r e
  rw [hn]; simp

/-! ## Relations -/

theorem PRel.refl (w : World) (π : Place) : PRel w π π := ⟨rfl, .same⟩

theorem ORel.refl (w : World) (o : Outcome) : ORel w o o := by
  cases o with
  | val v => exact .val .same
  | violation S hS => exact .violation id

theorem ORel.hasPresent {w : World} {o o' : Outcome} (h : ORel w o o') (hp : o.HasPresent) :
    o'.HasPresent := by
  cases h with
  | val _ =>
    obtain ⟨s, hs, -⟩ := hp
    simp [Outcome.sources] at hs
  | violation hp' => exact hp' hp

theorem ORel.noValue {w : World} {o o' : Outcome} (h : ORel w o o') : o.NoValue ↔ o'.NoValue := by
  cases h with
  | @val v v' _ => exact ⟨fun h => absurd rfl (h v), fun h => absurd rfl (h v')⟩
  | violation _ =>
    exact ⟨(fun _ x hx => by cases hx), (fun _ x hx => by cases hx)⟩

theorem ORel.isBool {w : World} {o o' : Outcome} (h : ORel w o o') (b : Bool) :
    o.IsBool b = o'.IsBool b := by
  cases h with
  | val hv => cases hv <;> rfl
  | violation _ => rfl

theorem VRel.view {w : World} {v v' : Value} (h : VRel w v v') : Lemma.Ir.view v = Lemma.Ir.view v' := by
  cases h <;> rfl

theorem VRel.eq_of_view {w : World} {v v' : Value} (h : VRel w v v') (hv : Lemma.Ir.view v ≠ none) :
    v' = v := by
  cases h with
  | same => rfl
  | _ => exact absurd rfl hv

theorem VRel.asList_none {w : World} {v v' : Value} (h : VRel w v v') :
    v.asList? = none ↔ v'.asList? = none := by
  cases h <;> simp [Value.asList?]

theorem VRel.asList_some {w : World} {v v' : Value} {ts : List Thunk} (h : VRel w v v')
    (hv : v.asList? = some ts) : ∃ ts', v'.asList? = some ts' ∧ ts.length = ts'.length ∧
      ∀ (k : Nat) t t', ts[k]? = some t → ts'[k]? = some t' → TRel w t t' := by
  cases h with
  | same =>
    refine ⟨ts, hv, rfl, fun k t t' h1 h2 => ?_⟩
    rw [h1] at h2; cases h2; exact .same
  | range _ _ => simp [Value.asList?] at hv
  | inst _ => simp [Value.asList?] at hv
  | list hl h =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    exact ⟨_, rfl, hl, h⟩
  | @keyed rows rows' hl hi _ _ _ =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    refine ⟨_, rfl, by simp [hl], fun k t t' h1 h2 => ?_⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at h1 h2
    obtain ⟨r, hr, rfl⟩ := h1
    obtain ⟨r', hr', rfl⟩ := h2
    exact .ready (.inst (hi k r r' hr hr'))

theorem VRel.inst_left {w : World} {j : Instance} {v' : Value} (h : VRel w (.inst j) v') :
    ∃ j', v' = .inst j' ∧ IRel w j j' := by
  cases h with
  | same => exact ⟨j, rfl, .same⟩
  | inst h => exact ⟨_, rfl, h⟩

theorem IRel.definition {w : World} {i i' : Instance} (h : IRel w i i') :
    i'.definition = i.definition := by
  cases h <;> rfl

theorem IRel.path {w : World} {i i' : Instance} (h : IRel w i i') :
    Key.Gen w i.path i'.path := by
  cases h with
  | same => exact Key.Gen.refl _ _
  | mk hp _ _ _ => exact hp

namespace QuerySimBasic

/-- Arguments with the same labels at the same indices and related thunks find the same label at
the same index. -/
theorem find_rel {w : World} (l : Nat) : ∀ {args args' : List (Nat × Thunk)},
    args.length = args'.length →
    (∀ (k : Nat) a a', args[k]? = some a → args'[k]? = some a' → a.1 = a'.1) →
    (∀ (k : Nat) a a', args[k]? = some a → args'[k]? = some a' → TRel w a.2 a'.2) →
    (args.find? (·.1 = l) = none ∧ args'.find? (·.1 = l) = none) ∨
      ∃ a a', args.find? (·.1 = l) = some a ∧ args'.find? (·.1 = l) = some a' ∧ TRel w a.2 a'.2
  | [], [], _, _, _ => Or.inl ⟨rfl, rfl⟩
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | a :: xs, a' :: xs', hl, hm, ht => by
    have h0 : a.1 = a'.1 := hm 0 a a' rfl rfl
    by_cases ha : a.1 = l
    · exact Or.inr ⟨a, a', by simp [ha], by simp [← h0, ha],
        ht 0 a a' rfl rfl⟩
    · have ha' : ¬ a'.1 = l := h0 ▸ ha
      simp only [List.find?_cons, ha, ha', decide_false]
      exact find_rel l (by simpa using hl) (fun k x x' h1 h2 => hm (k + 1) x x' h1 h2)
        (fun k x x' h1 h2 => ht (k + 1) x x' h1 h2)

end QuerySimBasic

theorem IRel.argument_none {w : World} {i i' : Instance} (h : IRel w i i') (l : Nat) :
    i.argument l = none ↔ i'.argument l = none := by
  cases h with
  | same => exact Iff.rfl
  | mk _ hl hm ht =>
    simp only [Instance.argument, Instance.arguments, Option.map_eq_none_iff]
    rcases QuerySimBasic.find_rel l hl hm ht with ⟨h1, h2⟩ | ⟨a, a', h1, h2, -⟩
    · simp [h1, h2]
    · simp [h1, h2]

theorem IRel.argument_some {w : World} {i i' : Instance} (h : IRel w i i') {l : Nat}
    {t : Thunk} (ht : i.argument l = some t) : ∃ t', i'.argument l = some t' ∧ TRel w t t' := by
  cases h with
  | same => exact ⟨t, ht, .same⟩
  | mk _ hl hm hr =>
    simp only [Instance.argument, Instance.arguments] at ht ⊢
    rcases QuerySimBasic.find_rel l hl hm hr with ⟨h1, -⟩ | ⟨a, a', h1, h2, hta⟩
    · simp [h1] at ht
    · rw [h1] at ht
      simp only [Option.map_some, Option.some.injEq] at ht
      subst ht
      exact ⟨a'.2, by rw [h2]; rfl, hta⟩

theorem FRel.instance {w : World} : ∀ {Φ Ψ : Frame}, FRel w Φ Ψ → IRel w Φ.instance Ψ.instance
  | _, _, .same => .same
  | _, _, .base h => h
  | _, _, .keep h _ => by have r := FRel.instance h; exact r
  | _, _, .elem h _ _ _ _ => by have r := FRel.instance h; exact r

theorem FRel.owner {w : World} : ∀ {Φ Ψ : Frame}, FRel w Φ Ψ → Ψ.owner = Φ.owner
  | _, _, .same => rfl
  | _, _, .base _ => rfl
  | _, _, .keep h _ => by have r := FRel.owner h; exact r
  | _, _, .elem h _ _ _ _ => by have r := FRel.owner h; exact r

theorem FRel.ofInstance {w : World} {i i' : Instance} (h : IRel w i i') (o : Option Nat) :
    FRel w (i.frameOf o) (i'.frameOf o) :=
  .base h

theorem FRel.keyOf {w : World} {Φ Ψ : Frame} (h : FRel w Φ Ψ) (l : Nat) :
    Key.Gen w (Φ.keyOf l) (Ψ.keyOf l) :=
  (IRel.path (FRel.instance h)).append_label l

namespace QuerySimBasic

/-- The positions of related frames: the same, or a position that is not `0` becoming `0`. -/
theorem FRel.positions {w : World} : ∀ {Φ Ψ : Frame},
    FRel w Φ Ψ → List.Forall₂ (fun j j' => j' = j ∨ (j ≠ 0 ∧ j' = 0)) Φ.positions Ψ.positions
  | _, _, .same => List.forall₂_same.mpr fun _ _ => Or.inl rfl
  | _, _, .base _ => List.Forall₂.nil
  | _, _, .keep h _ => List.Forall₂.cons (Or.inl rfl) (FRel.positions h)
  | _, _, .elem h hj _ _ _ => List.Forall₂.cons (Or.inr ⟨hj, rfl⟩) (FRel.positions h)

/-- Positions appended after an application or a position: each stays or becomes `0`. -/
theorem gen_positions {w : World} {ps ps' : List Nat}
    (h : List.Forall₂ (fun j j' => j' = j ∨ (j ≠ 0 ∧ j' = 0)) ps ps') :
    ∀ {K K' : Key}, Key.Gen w K K' →
      (∃ p s p' s', K = p ++ [s] ∧ K' = p' ++ [s'] ∧
        ((∃ n : Nat, s = .application n) ∨ ∃ k : Nat, s = .position k)) →
      Key.Gen w (K ++ ps.map .position) (K' ++ ps'.map .position) := by
  induction h with
  | nil => intro K K' hg _; simpa using hg
  | @cons j j' rest rest' hj _ ih =>
    intro K K' hg hK
    have hg' : Key.Gen w (K ++ [.position j]) (K' ++ [.position j']) := by
      rcases hj with rfl | ⟨hj0, rfl⟩
      · exact .same hg
      · obtain ⟨p, s, p', s', rfl, rfl, hs⟩ := hK
        have := Key.Gen.elem (j := j) hg hs (by omega)
        simpa using this
    have := ih hg' ⟨K, .position j, K', .position j', rfl, rfl, Or.inr ⟨j, rfl⟩⟩
    simpa using this

theorem FRel.length {w : World} : ∀ {Φ Ψ : Frame}, FRel w Φ Ψ → Ψ.bound.length = Φ.bound.length
  | _, _, .same => rfl
  | _, _, .base _ => rfl
  | _, _, .keep h _ => congrArg (· + 1) (FRel.length h)
  | _, _, .elem h _ _ _ _ => congrArg (· + 1) (FRel.length h)

end QuerySimBasic

theorem FRel.applyPath {w : World} {Φ Ψ : Frame} (h : FRel w Φ Ψ) (n : Nat) :
    Key.Gen w (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
      (Ψ.instance.path ++ [.application n] ++ Ψ.positions.map .position) :=
  QuerySimBasic.gen_positions (QuerySimBasic.FRel.positions h)
    (.same (IRel.path (FRel.instance h)))
    ⟨_, _, _, _, rfl, rfl, Or.inl ⟨n, rfl⟩⟩

/-- A binder of a related frame keeps its thunk and position, or is the unknown element of a list
that may have a `present` source in the target. -/
theorem FRel.bound {w : World} : ∀ {Φ Ψ : Frame}, FRel w Φ Ψ → ∀ (k : Nat) {t : Thunk} {j : Nat}
    {op : Expr}, Φ.bound[k]? = some ((t, j), op) →
    ∃ t' j', Ψ.bound[k]? = some ((t', j'), op) ∧
      ((j' = j ∧ TRel w t t') ∨
        (j ≠ 0 ∧ j' = 0 ∧ ∃ l b Ψk, op.bodyOp? = some (l, b) ∧ t' = .pending l Ψk ∧
          MayBePresent w ⟨Ψk, l⟩ ∧ ElemCov w ⟨Ψk, l⟩ t))
  | _, _, .same, _, t, j, _, hk => ⟨t, j, hk, Or.inl ⟨rfl, .same⟩⟩
  | _, _, .base _, _, _, _, _, hk => by simp [Frame.bound] at hk
  | _, _, .keep h ht, 0, _, _, _, hk => by
    simp only [Frame.extend, Frame.bound, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hk ⊢
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
    exact ⟨_, _, ⟨⟨rfl, rfl⟩, rfl⟩, Or.inl ⟨rfl, ht⟩⟩
  | _, _, .keep h _, k + 1, _, _, _, hk => by
    simp only [Frame.extend, Frame.bound, List.getElem?_cons_succ] at hk ⊢
    exact FRel.bound h k hk
  | _, _, .elem (l := l) (b := b) h hj hop hp hc, 0, _, _, _, hk => by
    simp only [Frame.extend, Frame.bound, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hk ⊢
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
    exact ⟨_, _, ⟨⟨rfl, rfl⟩, rfl⟩, Or.inr ⟨hj, rfl, l, b, _, hop, rfl, hp, hc⟩⟩
  | _, _, .elem h _ _ _ _, k + 1, _, _, _, hk => by
    simp only [Frame.extend, Frame.bound, List.getElem?_cons_succ] at hk ⊢
    exact FRel.bound h k hk

theorem FRel.bound_none {w : World} {Φ Ψ : Frame} (h : FRel w Φ Ψ) (k : Nat) :
    Φ.bound[k]? = none ↔ Ψ.bound[k]? = none := by
  simp only [List.getElem?_eq_none_iff, QuerySimBasic.FRel.length h]

theorem FRel.isElement {w : World} {π π' : Place} (h : PRel w π π') (he : π.IsElement) :
    π'.IsElement := by
  obtain ⟨k, hx, hk⟩ := he
  obtain ⟨he', hΦ⟩ := h
  simp only [Frame.positions, List.getElem?_map, Option.map_eq_some_iff] at hk
  obtain ⟨⟨⟨t, j⟩, op⟩, hb, hj⟩ := hk
  simp only at hj
  subst hj
  obtain ⟨t', j', hb', hr⟩ := FRel.bound hΦ k hb
  have hj' : j' = 0 := by
    rcases hr with ⟨rfl, -⟩ | ⟨h0, -⟩
    · rfl
    · exact absurd rfl h0
  refine ⟨k, he' ▸ hx, ?_⟩
  simp [Frame.positions, List.getElem?_map, hb', hj']

theorem FRel.sizeFrame {w : World} {Φ Ψ : Frame} (h : FRel w Φ Ψ)
    (hΦ : Φ = Φ.instance.sizeFrame) : Ψ = Ψ.instance.sizeFrame := by
  cases h with
  | same => exact hΦ
  | base _ =>
    simp only [Instance.sizeFrame, Frame.instance, Frame.mk.injEq] at hΦ ⊢
    exact ⟨trivial, hΦ.2⟩
  | keep _ _ => simp [Frame.extend, Instance.sizeFrame, Frame.instance] at hΦ
  | elem _ _ _ _ _ => simp [Frame.extend, Instance.sizeFrame, Frame.instance] at hΦ

/-! ## Covered outcomes -/

theorem Covered.of_mayOut {w : World} {π : Place} {o : Outcome} (h : MayOut w π o) :
    Covered w π o :=
  Or.inl ⟨o, h, ORel.refl w o⟩

theorem Covered.mayBePresent {w : World} {π : Place} {o : Outcome} (h : Covered w π o)
    (hp : o.HasPresent) : MayBePresent w π := by
  rcases h with ⟨o', ho', hr⟩ | ⟨hm, -⟩ | ⟨hm, -⟩
  · exact ⟨o', ho', hr.hasPresent hp⟩
  · exact hm
  · exact hm

theorem Covered.free {w : World} {π : Place} {o : Outcome} (hp : MayBePresent w π)
    (hv : ∀ v, o = .val v → v.Rigid) : Covered w π o := by
  obtain ⟨o₁, h₁, hp₁⟩ := hp
  exact Covered.of_mayOut (.free h₁ hp₁ hv)

/-- A rigid value or an instance relates to every value it holds a hole for: a hole is a list. -/
theorem VHole.vrel {w : World} {π : Place} {v v' : Value} (h : VHole w π v v')
    (hn : v.Rigid ∨ ∃ j, v = .inst j) : VRel w v v' := by
  induction h with
  | rel h => exact h
  | list hv =>
    rcases hn with hn | ⟨j, rfl⟩
    · rw [hn.asList_none] at hv; cases hv
    · simp [Value.asList?] at hv
  | range _ _ iha ihb =>
    rcases hn with hn | ⟨j, hj⟩
    · cases hn with
      | scalar h => simp [view] at h
      | range ha hb => exact .range (iha (Or.inl ha)) (ihb (Or.inl hb))
    · cases hj

theorem Covered.exact {w : World} {π : Place} {o : Outcome} (h : Covered w π o)
    (hn : ∀ v, o = .val v → v.Rigid ∨ ∃ j, v = .inst j) : ∃ o', MayOut w π o' ∧ ORel w o o' := by
  rcases h with h | ⟨-, v, ts, rfl, hv, -⟩ | ⟨-, v, v', rfl, hm, hh⟩
  · exact h
  · rcases hn v rfl with hn | ⟨j, rfl⟩
    · rw [hn.asList_none] at hv; cases hv
    · simp [Value.asList?] at hv
  · exact ⟨_, hm, .val (hh.vrel (hn v rfl))⟩

theorem Covered.inst {w : World} {π : Place} {j : Instance} (h : Covered w π (.val (.inst j))) :
    ∃ j', MayOut w π (.val (.inst j')) ∧ IRel w j j' := by
  obtain ⟨o', ho', hr⟩ := h.exact (fun v hv => by cases hv; exact Or.inr ⟨j, rfl⟩)
  cases hr with
  | val hv =>
    obtain ⟨j', rfl, hj⟩ := VRel.inst_left hv
    exact ⟨j', ho', hj⟩

theorem ElemCov.of_trel {w : World} {π : Place} {t t' : Thunk} (ht : ElemFrom w π t')
    (h : TRel w t t') : ElemCov w π t := by
  cases h with
  | same =>
    cases t with
    | ready v => exact .ready ht .ready (ORel.refl w _)
    | pending e Φ => exact .pending ht .same
  | ready hv => exact .ready ht .ready (.val hv)
  | pending hΦ => exact .pending ht hΦ

/-- The elements of a covered list are covered, by the place's lists or because the place may have a
`present` source. -/
theorem Covered.list {w : World} {π : Place} {v : Value} {ts : List Thunk}
    (h : Covered w π (.val v)) (hv : v.asList? = some ts) :
    ((∃ v', MayOut w π (.val v') ∧ VRel w v v') ∨ MayBePresent w π) ∧ ∀ t ∈ ts, ElemCov w π t := by
  rcases h with ⟨o', ho', hr⟩ | ⟨hp, v₀, ts₀, he, hv₀, hall⟩ | ⟨hp, v₀, v', he, hm, hh⟩
  · cases hr with
    | @val _ v' hvv =>
      refine ⟨Or.inl ⟨v', ho', hvv⟩, fun t ht => ?_⟩
      obtain ⟨ts', hts', hl, hrel⟩ := VRel.asList_some hvv hv
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ht
      have hk' : k < ts'.length := by
        rw [← hl]; exact (List.getElem?_eq_some_iff.mp hk).1
      have ht' : ts'[k]? = some ts'[k] := List.getElem?_eq_getElem hk'
      exact ElemCov.of_trel (.list ho' hts' (List.mem_of_getElem? ht')) (hrel k t _ hk ht')
  · cases he
    rw [hv] at hv₀
    cases hv₀
    exact ⟨Or.inr hp, hall⟩
  · cases he
    cases hh with
    | rel hvv =>
      refine ⟨Or.inl ⟨v', hm, hvv⟩, fun t ht => ?_⟩
      obtain ⟨ts', hts', hl, hrel⟩ := VRel.asList_some hvv hv
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ht
      have hk' : k < ts'.length := by
        rw [← hl]; exact (List.getElem?_eq_some_iff.mp hk).1
      have ht' : ts'[k]? = some ts'[k] := List.getElem?_eq_getElem hk'
      exact ElemCov.of_trel (.list hm hts' (List.mem_of_getElem? ht')) (hrel k t _ hk ht')
    | list hv' hall =>
      rw [hv] at hv'
      cases hv'
      exact ⟨Or.inr hp, hall⟩
    | range => simp [Value.asList?] at hv

theorem MayBePresent.violation {w : World} {π : Place} (h : MayBePresent w π) :
    ∃ S hS, MayOut w π (.violation S hS) ∧ (Outcome.violation S hS).HasPresent := by
  obtain ⟨o, ho, hp⟩ := h
  cases o with
  | val v =>
    obtain ⟨s, hs, -⟩ := hp
    simp [Outcome.sources] at hs
  | violation S hS => exact ⟨S, hS, ho, hp⟩

theorem ElemCov.pass {w : World} {π ρ : Place} {t : Thunk} (hr : MayRead' w π ρ)
    (hf : Place.Flows π ρ) (h : ElemCov w ρ t) : ElemCov w π t := by
  cases h with
  | pending ht hΦ => exact .pending (.pass hr hf ht) hΦ
  | scalar hv => exact .scalar hv
  | ready ht ho hor => exact .ready (.pass hr hf ht) ho hor

/-- A target place passes on the holes of a place it may read along which its value flows. -/
theorem VHole.pass {w : World} {π ρ : Place} {v v' : Value} (hr : MayRead' w π ρ)
    (hf : Place.Flows π ρ) (h : VHole w ρ v v') : VHole w π v v' := by
  induction h with
  | rel h => exact .rel h
  | list hv hel => exact .list hv (fun t ht => ElemCov.pass hr hf (hel t ht))
  | range _ _ iha ihb => exact .range iha ihb

/-- A target place covers what a place it may read covers, when it passes on the elements of that
place by how it reads it (`ElemFrom.pass`, `ElemFrom.member`, `ElemFrom.picked`). -/
theorem ElemCov.lift {w : World} {π ρ : Place} {t : Thunk}
    (hf : ∀ t, ElemFrom w ρ t → ElemFrom w π t) (h : ElemCov w ρ t) : ElemCov w π t := by
  cases h with
  | pending ht hΦ => exact .pending (hf _ ht) hΦ
  | scalar hv => exact .scalar hv
  | ready ht ho hor => exact .ready (hf _ ht) ho hor

/-- A target place passes on the holes of a place whose elements it passes on. -/
theorem VHole.lift {w : World} {π ρ : Place} {v v' : Value}
    (hf : ∀ t, ElemFrom w ρ t → ElemFrom w π t) (h : VHole w ρ v v') : VHole w π v v' := by
  induction h with
  | rel h => exact .rel h
  | list hv hel => exact .list hv (fun t ht => ElemCov.lift hf (hel t ht))
  | range _ _ iha ihb => exact .range iha ihb

/-- A list whose elements are covered by what a place may read is covered there when the place may
have a `present` source. -/
theorem Covered.of_present_list {w : World} {π : Place} {v : Value} {ts : List Thunk}
    (hp : MayBePresent w π) (hv : v.asList? = some ts) (h : ∀ t ∈ ts, ElemCov w π t) :
    Covered w π (.val v) :=
  Or.inr (Or.inl ⟨hp, v, ts, rfl, hv, h⟩)

/-- A value is covered at a place that may have a `present` source and a value it holds holes
for. -/
theorem Covered.of_hole {w : World} {π : Place} {v v' : Value} (hp : MayBePresent w π)
    (hm : MayOut w π (.val v')) (h : VHole w π v v') : Covered w π (.val v) :=
  Or.inr (Or.inr ⟨hp, v, v', rfl, hm, h⟩)

/-! ## The world -/

theorem Shape.congr {c c' : Ctx} (hp : c.prog = c'.prog) (ha : c.ann = c'.ann) {d l : Nat}
    {T : Ty} {rv : ReqVal} (h : Shape c d l T rv) : Shape c' d l T rv := by
  have he : c'.evidence = c.evidence := Ctx.evidence_eq hp.symm ha.symm
  induction h with
  | boolean => exact .boolean
  | number h => exact .number h
  | text h hs => exact .text h hs
  | amount h hf hu hd =>
    refine .amount h hf ?_ ?_
    · rw [he, ← hp]; exact hu
    · rw [← hp]; exact hd
  | ratio h => exact .ratio h
  | range _ _ iha ihb => exact .range iha ihb
  | list he' _ ih => exact .list he' ih
  | rowsInst => exact .rowsInst
  | rowsRow => exact .rowsRow

/-- What an application place may be is the instance that its rule makes. -/
theorem MayOut.apply_inv {w : World} {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    {j : Instance} (h : MayOut w ⟨Φ, .apply f n args⟩ (.val (.inst j))) :
    j = .mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ)) := by
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ =>
      cases hs with
      | apply => rfl
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  | free _ _ hv => exact absurd rfl ((hv _ rfl).ne_inst j)
  | split _ _ _ hv => exact absurd rfl ((hv _ rfl).ne_inst j)
  | unknown _ hv => exact absurd rfl ((hv _ rfl).ne_inst j)
  | pick hx _ _ _ _ => simp [Expr.picksFrom?] at hx
  | pickFree _ _ _ hv => exact absurd rfl ((hv _ rfl).ne_inst j)
  | changing hb _ _ => simp [Expr.bodyOp?] at hb

theorem World.Dep.trans {w : World} {π ρ τ : Place} (h : World.Dep w π ρ)
    (h' : World.Dep w ρ τ) : World.Dep w π τ := by
  induction h' with
  | here => exact h
  | read _ hr ih => exact .read ih hr
  | list _ hb ih => exact .list ih hb
  | pick _ hx ih => exact .pick ih hx
  | bound _ hk ih => exact .bound ih hk
  | elem _ ht ih => exact .elem ih ht

theorem SimAgree.dep {w₁ w₂ : World} {O₁ O₂ : Key → Prop} {π ρ : Place}
    (h : SimAgree w₁ w₂ O₁ O₂ π) (hd : World.Dep w₁ π ρ) : SimAgree w₁ w₂ O₁ O₂ ρ :=
  fun τ hτ => h τ (hd.trans hτ)

theorem SimAgree.read {w₁ w₂ : World} {O₁ O₂ : Key → Prop} {π ρ : Place}
    (h : SimAgree w₁ w₂ O₁ O₂ π) (hr : MayRead' w₁ π ρ) : SimAgree w₁ w₂ O₁ O₂ ρ :=
  h.dep (.read .here hr)

theorem SimAgree.local {w₁ w₂ : World} {O₁ O₂ : Key → Prop} {π : Place}
    (h : SimAgree w₁ w₂ O₁ O₂ π) : LocalAgree w₁ w₂ O₁ O₂ π :=
  h π .here

/-! ## The pairs of worlds -/

/-- At the fixpoint, a place that changes in the world of the requests that widen `c` may have a
`present` source there. -/
theorem widening_fix {c : Ctx} {A : Annotations} (hS : Setup c A) (ρ : Place)
    (hc : (c.widening A).Changes ρ) : MayBePresent (c.widening A) ρ :=
  QueryDepthW.Fix.fix_changes (QueryDepthW.Fix.fix_exists hS) hc

/-- The keys that a request that widens `c` may yet supply: the keys of the members with a `given`
and no fallback that a request can supply and that `c` does not supply. -/
def Ctx.openW (c : Ctx) (k : Key) : Prop :=
  c.req k = none ∧ c.evidence.KeyOfNoFallback c.prog k ∧ c.evidence.KeyOf c.prog k

/-- The request of a setup, as the request of a target of the simulation. -/
theorem Setup.planned' {c : Ctx} {A : Annotations} (hS : Setup c A) : Planned c.prog c.ann := by
  rw [hS.ann]
  exact hS.planned

/-- A world whose requests widen `c` may yet supply the member of a frame that a frame becomes,
whose key matches a key that a request that widens `c` may yet supply. -/
theorem widening_sup₂ {c : Ctx} {Ch : Place → Prop} {Φ₁ Φ₂ : Frame} {l : Nat} {K : Key}
    (hΦ : FRel (c.wideningCh Ch) Φ₁ Φ₂) (hm : Key.Matches (Φ₁.keyOf l) K) (ho : c.openW K) :
    (c.wideningCh Ch).Supplies Φ₂ l :=
  ⟨K, (FRel.keyOf hΦ l).matches (fun h => h) hm ho.2.2.rowsSited, ho⟩

/-- No key that a request that widens `c` may yet supply is the key of a list: a list that a request
can supply has a fallback. -/
theorem openW_no_list {c : Ctx} {A : Annotations} (hS : Setup c A) {K p : Key} {l d : Nat}
    {D : Definition} {m : MemberDecl} {E : Elem} (ho : c.openW K) (hK : K = p ++ [.label l])
    (hs : c.evidence.site p = some d) (hD : c.prog.definitions[d]? = some D)
    (hmm : D.member l = some m) : m.ty ≠ .list E := by
  intro hE
  subst hK
  have hev : c.evidence = Evidence.ofPlan c.prog A := by
    unfold Ctx.evidence
    rw [hS.ann]
  have hin : c.evidence.ListInput c.prog (p ++ [.label l]) := by
    obtain ⟨p', l', d', D', m', hk', hs', hD', hm', hg, hsu, hse⟩ := ho.2.2
    obtain ⟨hp, hl⟩ := List.append_inj' hk' rfl
    have hl' : l = l' := by simpa using hl
    subst hl' hp
    cases hs.symm.trans hs'
    cases hD.symm.trans hD'
    cases hmm.symm.trans hm'
    exact ⟨p, l, d, D, m, E, rfl, hs, hD, hmm, hg, hE, hsu, hse⟩
  rw [hev] at hin
  have hfb := hS.planned.hlists _ hin
  rw [← hev] at hfb
  obtain ⟨p₁, l₁, d₁, D₁, m₁, e, hk₁, hs₁, hD₁, hm₁, he₁⟩ := hfb
  obtain ⟨p₂, l₂, d₂, D₂, m₂, hk₂, hs₂, hD₂, hm₂, he₂⟩ := ho.2.1
  rw [hk₁] at hk₂
  obtain ⟨hp, hl⟩ := List.append_inj' hk₂ rfl
  have hl' : l₁ = l₂ := by simpa using hl
  subst hl' hp
  cases hs₁.symm.trans hs₂
  cases hD₁.symm.trans hD₂
  cases hm₁.symm.trans hm₂
  rw [he₁] at he₂
  cases he₂

/-- The requests that widen an extension, into the requests that widen the request it extends
(Shrinking). -/
theorem SimWorlds.widening {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c') :
    SimWorlds (c'.widening A) (c.widening A) c'.openW c.openW where
  prog := hE.1
  δ := hE.2.1
  ann := hE.2.2.1
  planned := hS.planned'
  intake₁ := hS'.intake
  intake₂ := hS.intake
  open₁ := fun _ h => ⟨h.1, h.2.2⟩
  open₂ := fun _ h => ⟨h.1, h.2.2⟩
  pend₂ := fun _ _ _ h _ => h.2.1
  sup₁ := fun _ _ h => h
  sup₂ := fun hΦ _ _ hm ho => widening_sup₂ hΦ hm ho
  nolist₂ := fun _ => openW_no_list hS
  fix₁ := widening_fix hS'
  fix₂ := widening_fix hS

/-- The world of the answer of an extension, into the requests that widen the request it extends
(Covering; Done with the extension the request itself). -/
theorem SimWorlds.answer {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c') :
    SimWorlds (c'.answerWorld) (c.widening A) c'.openW c.openW where
  prog := hE.1
  δ := hE.2.1
  ann := hE.2.2.1
  planned := hS.planned'
  intake₁ := hS'.intake
  intake₂ := hS.intake
  open₁ := fun _ h => ⟨h.1, h.2.2⟩
  open₂ := fun _ h => ⟨h.1, h.2.2⟩
  pend₂ := fun _ _ _ h _ => h.2.1
  sup₁ := fun _ _ h => h
  sup₂ := fun hΦ _ _ hm ho => widening_sup₂ hΦ hm ho
  nolist₂ := fun _ => openW_no_list hS
  fix₁ := fun _ h => h.elim
  fix₂ := widening_fix hS

/-- The world of an accepted request that supplies what it supplies and may yet supply nothing, into
the requests that a plan of the program accepts (Unavoidable), when a place that changes in that
world may have a `present` source there. -/
theorem SimWorlds.accepting {c τ : Ctx} {A : Annotations} (hS : Setup c A)
    (hτ : Setup τ A) (hacc : c.Accepts τ)
    (hfix : ∀ ρ, (c.accepting A).Changes ρ → MayBePresent (c.accepting A) ρ) :
    SimWorlds ⟨τ, fun _ _ => False, False, fun _ => False, 0⟩ (c.accepting A)
      (fun _ => False) (fun k => c.evidence.KeyOf c.prog k) where
  prog := hacc.1
  δ := hacc.2.1
  ann := hacc.2.2.1
  planned := hS.planned'
  intake₁ := hτ.intake
  intake₂ := ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h,
    Set.finite_empty.subset fun _ h => absurd rfl h⟩
  open₁ := fun _ h => h.elim
  open₂ := fun _ h => ⟨rfl, h⟩
  pend₂ := fun _ _ _ _ h => by cases h
  sup₁ := fun _ _ h => h.elim
  sup₂ := fun {Φ₁ Φ₂ l K} hΦ hF' hb hm ho => by
    have hF := hF' trivial
    have hk : τ.evidence.KeyOf τ.prog K := by
      rw [Ctx.evidence_eq hacc.1 hacc.2.2.1, hacc.1]
      exact ho
    obtain ⟨D, m, hD, hmm, hg, hsu, -⟩ := Ren.ms_key_member hF hm hk
    refine ⟨hb, D, m, ?_, hmm, hg, hsu⟩
    rw [IRel.definition (FRel.instance hΦ), ← hacc.1]
    exact hD
  nolist₂ := fun h => (h trivial).elim
  fix₁ := fun _ h => h.elim
  fix₂ := hfix

end Lemma.Ir
