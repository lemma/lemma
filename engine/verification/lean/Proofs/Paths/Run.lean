module
public import Proofs.Encode.IntakeRun

/-! A path with one more part: where the instance site of a path is read from that of the path
before it (`Run`), and which paths the request makes (`Ctx.PathMade`) or may yet make
(`Ctx.PathPending`). `Key.one` is the path with every position `0` made `1`, whose site the Rust
keeps for a path that holds the position `0`. -/

@[expose] public section

namespace Lemma.Ir

/-! ## The site of a path with one more part -/

/-- A run over two parts of a key ends the first part at a definition, or the first part ends in
the label of a list whose position starts the second. -/
theorem Run.split {P : Program} {ev : Evidence} {d q : Nat} {k : Key} (h : Run P ev d k q) :
    ∀ p r : Key, k = p ++ r →
      (∃ d1, Run P ev d p d1 ∧ Run P ev d1 r q) ∨
        ∃ p' l j r', p = p' ++ [.label l] ∧ r = .position j :: r' := by
  induction h with
  | nil d =>
    intro p r hk
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hk.symm
    exact .inl ⟨d, .nil d, .nil d⟩
  | @app d n f l args ks e ha h ih =>
    intro p r hk
    cases p with
    | nil =>
      simp only [List.nil_append] at hk
      subst hk
      exact .inl ⟨d, .nil d, .app ha h⟩
    | cons s p' =>
      simp only [List.cons_append, List.cons.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rcases ih p' r rfl with ⟨d1, h1, h2⟩ | ⟨p'', l', j, r', rfl, rfl⟩
      · exact .inl ⟨d1, .app ha h1, h2⟩
      · exact .inr ⟨.application n :: p'', l', j, r', rfl, rfl⟩
  | @row d l j f D m ks e hD hm hg ht hj h ih =>
    intro p r hk
    cases p with
    | nil =>
      simp only [List.nil_append] at hk
      subst hk
      exact .inl ⟨d, .nil d, .row hD hm hg ht hj h⟩
    | cons s p' =>
      simp only [List.cons_append, List.cons.injEq] at hk
      obtain ⟨rfl, hk⟩ := hk
      cases p' with
      | nil =>
        simp only [List.nil_append] at hk
        subst hk
        exact .inr ⟨[], l, j, ks, rfl, rfl⟩
      | cons s' p'' =>
        simp only [List.cons_append, List.cons.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        rcases ih p'' r rfl with ⟨d1, h1, h2⟩ | ⟨p3, l', j', r', rfl, rfl⟩
        · exact .inl ⟨d1, .row hD hm hg ht hj h1, h2⟩
        · exact .inr ⟨.label l :: .position j :: p3, l', j', r', rfl, rfl⟩

theorem Run.nil_eq {P : Program} {ev : Evidence} {d q : Nat} (h : Run P ev d [] q) : d = q := by
  cases h; rfl

/-- The site of a path that ends in an application. -/
theorem Run.snoc_app {P : Program} {ev : Evidence} {d q n : Nat} {p : Key} :
    Run P ev d (p ++ [.application n]) q ↔
      ∃ d1 l args, Run P ev d p d1 ∧ ev.application d1 n = some (l, .apply q n args) := by
  constructor
  · intro h
    rcases h.split p _ rfl with ⟨d1, h1, h2⟩ | ⟨p', l, j, r', -, hr⟩
    · obtain ⟨l, f, args, ha, hf⟩ := h2.inv_app
      obtain rfl := hf.nil_eq
      exact ⟨d1, l, args, h1, ha⟩
    · simp at hr
  · rintro ⟨d1, l, args, h1, ha⟩
    exact h1.append (.app ha (.nil _))

/-- The site of a path that ends in a row of a list. -/
theorem Run.snoc_row {P : Program} {ev : Evidence} {d q l j : Nat} {p : Key} :
    Run P ev d (p ++ [.label l, .position j]) q ↔
      ∃ d1 D m, Run P ev d p d1 ∧ P.definitions[d1]? = some D ∧ D.member l = some m ∧
        m.expr.IsGiven ∧ (m.ty = .list (.inst {q}) ∨ m.ty = .list (.row q)) ∧ 1 ≤ j := by
  constructor
  · intro h
    rcases h.split p _ rfl with ⟨d1, h1, h2⟩ | ⟨p', l', j', r', -, hr⟩
    · obtain ⟨j', rest, f, D, m, hks, hD, hm, hg, ht, hj, hf⟩ := h2.inv_label
      simp only [List.cons.injEq, Segment.position.injEq] at hks
      obtain ⟨rfl, rfl⟩ := hks
      obtain rfl := hf.nil_eq
      exact ⟨d1, D, m, h1, hD, hm, hg, ht, hj⟩
    · simp at hr
  · rintro ⟨d1, D, m, h1, hD, hm, hg, ht, hj⟩
    exact h1.append (.row hD hm hg ht hj (.nil _))

/-- A path that ends in a label is of no instance. -/
theorem Run.not_snoc_label {P : Program} {ev : Evidence} {d q l : Nat} {p : Key} :
    ¬ Run P ev d (p ++ [.label l]) q := by
  intro h
  rcases h.split p _ rfl with ⟨d1, -, h2⟩ | ⟨p', l', j', r', -, hr⟩
  · obtain ⟨j', rest, f, D, m, hks, -⟩ := h2.inv_label
    simp at hks
  · simp at hr

/-- A path of an instance that ends in a position has the label of a list before it. -/
theorem Run.snoc_position {P : Program} {ev : Evidence} {d q j : Nat} {p : Key}
    (h : Run P ev d (p ++ [.position j]) q) : ∃ p' l, p = p' ++ [.label l] := by
  rcases h.split p _ rfl with ⟨d1, -, h2⟩ | ⟨p', l', j', r', hp, -⟩
  · exact absurd h2 Run.not_position
  · exact ⟨p', l', hp⟩

/-! ## The path with every position `0` made `1` -/

/-- A part with the position `0` made `1`. -/
def Segment.one : Segment → Segment
  | .position 0 => .position 1
  | s => s

/-- A path with every position `0` made `1`. -/
def Key.one (k : Key) : Key := k.map Segment.one

@[simp] theorem Key.one_nil : Key.one [] = [] := rfl

@[simp] theorem Key.one_append (p r : Key) : Key.one (p ++ r) = Key.one p ++ Key.one r := by
  simp [Key.one]

theorem Segment.one_of_ne {s : Segment} (h : s ≠ .position 0) : s.one = s := by
  cases s with
  | position j =>
    cases j with
    | zero => exact absurd rfl h
    | succ j => rfl
  | _ => rfl

/-- A path without the position `0` is kept. -/
theorem Key.one_of_not_mem {k : Key} (h : Segment.position 0 ∉ k) : Key.one k = k := by
  induction k with
  | nil => rfl
  | cons s k ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [Key.one, List.map_cons] at ih ⊢
    rw [ih h.2, Segment.one_of_ne (fun e => h.1 e.symm)]

/-- A path of an instance holds no position `0`. -/
theorem Run.not_zero {P : Program} {ev : Evidence} {d q : Nat} {k : Key} (h : Run P ev d k q) :
    Segment.position 0 ∉ k := by
  induction h with
  | nil => simp
  | app _ _ ih => simpa using ih
  | row _ _ _ _ hj _ ih =>
    simp only [List.mem_cons, not_or]
    exact ⟨by simp, by simp; omega, ih⟩

/-- The rows of a path are at positions from 1. -/
def Key.RowsPositive (k : Key) : Prop :=
  ∀ q' l j rest, k = q' ++ [Segment.label l, .position j] ++ rest → 1 ≤ j

theorem Key.RowsPositive.tail {s : Segment} {k : Key} (h : Key.RowsPositive (s :: k)) :
    Key.RowsPositive k := fun q' l j rest hk => h (s :: q') l j rest (by rw [hk]; simp)

theorem Segment.one_eq_label {s : Segment} {l : Nat} (h : s.one = .label l) : s = .label l := by
  cases s with
  | position j => cases j <;> simp [Segment.one] at h
  | label l' => simpa [Segment.one] using h
  | application n => simp [Segment.one] at h

theorem Segment.one_eq_application {s : Segment} {n : Nat} (h : s.one = .application n) :
    s = .application n := by
  cases s with
  | position j => cases j <;> simp [Segment.one] at h
  | label l' => simp [Segment.one] at h
  | application n => simpa [Segment.one] using h

/-- A path whose rows are at positions from 1, and that is of an instance once every position `0`
is made `1`, holds no position `0`. -/
theorem Run.of_one {P : Program} {ev : Evidence} {d q : Nat} {ks : Key} (h : Run P ev d ks q) :
    ∀ k : Key, Key.one k = ks → Key.RowsPositive k → k = ks := by
  induction h with
  | nil d =>
    intro k hk _
    simpa [Key.one] using hk
  | @app d n f l args ks e ha h ih =>
    intro k hk hr
    cases k with
    | nil => simp [Key.one] at hk
    | cons s k' =>
      simp only [Key.one, List.map_cons, List.cons.injEq] at hk
      rw [Segment.one_eq_application hk.1, ih k' hk.2 hr.tail]
  | @row d l j f D m ks e hD hm hg ht hj h ih =>
    intro k hk hr
    cases k with
    | nil => simp [Key.one] at hk
    | cons s k' =>
      simp only [Key.one, List.map_cons, List.cons.injEq] at hk
      obtain ⟨h1, hk⟩ := hk
      cases k' with
      | nil => simp at hk
      | cons s' k'' =>
        simp only [List.map_cons, List.cons.injEq] at hk
        obtain ⟨h2, hk⟩ := hk
        obtain rfl := Segment.one_eq_label h1
        have hs' : s' = .position j := by
          cases s' with
          | position j' =>
            have := hr [] l j' k'' (by simp)
            rw [Segment.one_of_ne (by simp; omega)] at h2
            exact h2
          | label l' => simp [Segment.one] at h2
          | application n => simp [Segment.one] at h2
        rw [hs', ih k'' hk hr.tail.tail]

/-! ## The paths that a request makes -/

/-- The last two parts of a path with one more part that are the row of a list: the row is the
last part, or it is in the path before. -/
theorem Key.snoc_row_split {p q' rest : Key} {s : Segment} {l j : Nat}
    (h : p ++ [s] = q' ++ [.label l, .position j] ++ rest) :
    (rest = [] ∧ s = .position j ∧ p = q' ++ [.label l]) ∨
      ∃ rest', rest = rest' ++ [s] ∧ p = q' ++ [.label l, .position j] ++ rest' := by
  rcases List.eq_nil_or_concat' rest with rfl | ⟨rest', s', rfl⟩
  · left
    have h' : p ++ [s] = (q' ++ [.label l]) ++ [.position j] := by rw [h]; simp
    obtain ⟨hp, hs⟩ := List.append_inj' h' rfl
    exact ⟨rfl, by simpa using hs, hp⟩
  · right
    have h' : p ++ [s] = (q' ++ [.label l, .position j] ++ rest') ++ [s'] := by
      rw [h]; simp
    obtain ⟨hp, hs⟩ := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at hs
    subst hs
    exact ⟨rest', rfl, hp⟩

theorem Ctx.PathMade.nil (c : Ctx) : c.PathMade [] := by
  intro q' l j rest h
  simp at h

theorem Ctx.PathMade.rowsPositive {c : Ctx} {k : Key} (h : c.PathMade k) : Key.RowsPositive k :=
  fun q' l j rest hk => (h q' l j rest hk).choose_spec.2.1

/-- A path above a path that the request makes is made. -/
theorem Ctx.PathMade.prefix {c : Ctx} {p r : Key} (h : c.PathMade (p ++ r)) : c.PathMade p := by
  intro q' l j rest hk
  exact h q' l j (rest ++ r) (by rw [hk]; simp)

/-- A part that is no position keeps a path made. -/
theorem Ctx.pathMade_snoc {c : Ctx} {p : Key} {s : Segment} (hs : ∀ j, s ≠ .position j) :
    c.PathMade (p ++ [s]) ↔ c.PathMade p := by
  refine ⟨fun h => h.prefix, fun h q' l j rest hk => ?_⟩
  rcases Key.snoc_row_split hk with ⟨-, h1, -⟩ | ⟨rest', -, hp⟩
  · exact absurd h1 (hs j)
  · exact h q' l j rest' hp

/-- A position that is of no list keeps a path made. -/
theorem Ctx.pathMade_snoc_lone {c : Ctx} {p : Key} {j : Nat}
    (hp : ¬ ∃ p' l, p = p' ++ [Segment.label l]) :
    c.PathMade (p ++ [.position j]) ↔ c.PathMade p := by
  refine ⟨fun h => h.prefix, fun h q' l j' rest hk => ?_⟩
  rcases Key.snoc_row_split hk with ⟨-, -, h1⟩ | ⟨rest', -, hp'⟩
  · exact absurd ⟨q', l, h1⟩ hp
  · exact h q' l j' rest' hp'

/-- A row of a list is made when the path of the list is, and the request gives that many rows. -/
theorem Ctx.pathMade_snoc_row {c : Ctx} {p : Key} {l j : Nat} :
    c.PathMade (p ++ [.label l, .position j]) ↔
      c.PathMade p ∧ ∃ n, c.req (p ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n := by
  constructor
  · intro h
    exact ⟨h.prefix, h p l j [] (by simp)⟩
  · rintro ⟨h, hn⟩ q' l' j' rest hk
    have hk' : (p ++ [.label l]) ++ [.position j] = q' ++ [.label l', .position j'] ++ rest := by
      rw [← hk]; simp
    rcases Key.snoc_row_split hk' with ⟨-, h1, h2⟩ | ⟨rest', -, hp'⟩
    · simp only [Segment.position.injEq] at h1
      subst h1
      rw [← h2]
      exact hn
    · exact ((Ctx.pathMade_snoc (by simp)).mpr h) q' l' j' rest' hp'

/-- One more part keeps a path pending. -/
theorem Ctx.PathPending.snoc {c : Ctx} {p : Key} (h : c.PathPending p) (s : Segment) :
    c.PathPending (p ++ [s]) := by
  obtain ⟨q', l, j, rest, d, D, m, hk, hrest⟩ := h
  exact ⟨q', l, j, rest ++ [s], d, D, m, by rw [hk]; simp, hrest⟩

/-- One more part keeps a path that is not made and not pending so. -/
theorem Ctx.wrong_snoc {c : Ctx} {p : Key} (h : ¬ (c.PathMade p ∨ c.PathPending p))
    (s : Segment) : ¬ (c.PathMade (p ++ [s]) ∨ c.PathPending (p ++ [s])) := by
  rintro (hm | ⟨q', l, j, rest, d, D, m, hk, hq', hreq, hrest⟩)
  · exact h (.inl hm.prefix)
  · rcases Key.snoc_row_split hk with ⟨-, -, hp⟩ | ⟨rest', -, hp⟩
    · exact h (.inl (hp ▸ (Ctx.pathMade_snoc (by simp)).mpr hq'))
    · exact h (.inr ⟨q', l, j, rest', d, D, m, hp, hq', hreq, hrest⟩)

/-- A row of a list whose path is made is pending exactly when the request has no key for the
list, and the list may yet be given. -/
theorem Ctx.pathPending_row {c : Ctx} {p : Key} {l j : Nat} (hm : c.PathMade (p ++ [.label l])) :
    c.PathPending (p ++ [.label l, .position j]) ↔
      c.req (p ++ [.label l]) = none ∧ ∃ d D m, c.evidence.site p = some d ∧
        c.prog.definitions[d]? = some D ∧ D.member l = some m ∧ m.expr = .given l none ∧
        ¬ c.evidence.Sealed p l := by
  constructor
  · rintro ⟨q', l', j', rest, d, D, m, hk, hq', hreq, hrest⟩
    have hk' : (p ++ [.label l]) ++ [.position j] = q' ++ [.label l', .position j'] ++ rest := by
      rw [← hk]; simp
    rcases Key.snoc_row_split hk' with ⟨-, -, h2⟩ | ⟨rest', -, hp'⟩
    · obtain ⟨hp, hl⟩ := List.append_inj' h2 rfl
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
      subst hp hl
      exact ⟨hreq, d, D, m, hrest⟩
    · obtain ⟨n, hn, -⟩ := hm q' l' j' rest' hp'
      rw [hreq] at hn
      cases hn
  · rintro ⟨hreq, d, D, m, hrest⟩
    exact ⟨p, l, j, [], d, D, m, by simp, hm.prefix, hreq, hrest⟩

/-- A row of a list for which the request has a key is not pending. -/
theorem Ctx.not_pending_row {c : Ctx} {p : Key} {l j : Nat} (hm : c.PathMade (p ++ [.label l]))
    (hreq : c.req (p ++ [.label l]) ≠ none) : ¬ c.PathPending (p ++ [.label l, .position j]) :=
  fun h => hreq ((Ctx.pathPending_row hm).mp h).1

end Lemma.Ir
