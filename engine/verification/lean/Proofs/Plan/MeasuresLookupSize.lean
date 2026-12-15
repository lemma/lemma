module
public import Proofs.Plan.MeasuresLookupBase
public import Proofs.Math.LinkExact
public import Proofs.Plan.SameRational

/-! `has_const_size` and `same_const_size` of `engine/src/core/plan/measures.rs` (package PM-A): the
lookups of the Rust definitions as the lookups of the Lean ones, through `ProgramRep`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-! ## Lists related item by item -/

theorem meas_forall₂_getElem? {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (i : Nat) (b : β) (hb : m[i]? = some b) :
    ∃ a, l[i]? = some a ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hb
  | cons hr _ ih =>
    cases i with
    | zero => simp at hb; subst hb; exact ⟨_, rfl, hr⟩
    | succ i => exact ih i (by simpa using hb)

/-- What `find?` finds in two lists that are related item by item and a predicate that agrees. -/
theorem meas_forall₂_find {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, R a b → p a = q b) :
    (l.find? p = none ∧ m.find? q = none) ∨
      ∃ a b, l.find? p = some a ∧ m.find? q = some b ∧ R a b := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons a b _ _ hr _ ih =>
    rw [List.find?_cons, List.find?_cons, hpq a b hr]
    cases hq : q b
    · exact ih
    · exact Or.inr ⟨a, b, rfl, rfl, hr⟩

/-! ## The size of a unit -/

theorem find_size_rep {nodes : List ir.program.Node} {d : ir.program.Definition} {D : Definition}
    (hD : DefRep nodes d D) (m u : Usize) :
    plan.measures.find_size d m u ⦃ r =>
      (r = none ∧ D.size m.val u.val = none) ∨
        ∃ e ex, r = some e ∧ D.size m.val u.val = some ex ∧ ExprRep nodes e.val ex ⦄ := by
  refine spec_mono (find_size_spec d m u) ?_
  intro r hr
  rw [hr]
  rcases meas_forall₂_find hD.2.2 (p := fun t => decide (t.measure = m))
    (q := fun t => decide (t.measure = m.val)) (fun a b hab => by
      have := hab.1.1
      simp only [decide_eq_decide]
      constructor
      · intro h; rw [← this, h]
      · intro h; exact UScalar.eq_of_val_eq (by rw [this]; exact h)) with
    ⟨h1, h2⟩ | ⟨t, tb, h1, h2, hT⟩
  · left; simp [h1, Definition.size, h2]
  · rcases meas_forall₂_find hT.2 (p := fun ur => decide (ur.name = u))
      (q := fun ur => decide (ur.name = u.val)) (fun a b hab => by
        have := hab.1.1
        simp only [decide_eq_decide]
        constructor
        · intro h; rw [← this, h]
        · intro h; exact UScalar.eq_of_val_eq (by rw [this]; exact h)) with
      ⟨h3, h4⟩ | ⟨ur, ub, h3, h4, hU⟩
    · left; simp [h1, h3, Definition.size, h2, h4]
    · right
      exact ⟨ur.size, ub.size, by simp [h1, h3], by simp [Definition.size, h2, h4], hU.2⟩

/-- A node that stands for an expression is a number when the expression is. -/
theorem node_number {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) {n : ir.program.Node} (hn : nodes[i]? = some n) :
    (∃ r, n = .Number r) ↔ ∃ q, e = .number q := by
  have key : ∃ n', nodes[i]? = some n' ∧ ((∃ r, n' = .Number r) ↔ ∃ q, e = .number q) := by
    cases h <;> exact ⟨_, by assumption, by simp⟩
  obtain ⟨n', h1, h2⟩ := key
  rw [h1] at hn
  cases hn
  exact h2

/-- A node that stands for a number holds a number that stands for it. -/
theorem node_number_value {nodes : List ir.program.Node} {i : Nat} {q : ℚ}
    (h : ExprRep nodes i (.number q)) {n : ir.program.Node} (hn : nodes[i]? = some n) :
    ∃ r, n = .Number r ∧ Rational.Wf r ∧ Rational.toQ r = q := by
  cases h with
  | @number _ r _ hh hv hq _ =>
    rw [hh] at hn
    cases hn
    exact ⟨r, rfl, hv, hq⟩

/-! ## `same_number`, `has_const_size`, `same_const_size` -/

theorem node_of_rep {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : ∃ n, nodes[i]? = some n := by
  cases h <;> exact ⟨_, by assumption⟩

/-- What `same_number` does with two nodes. -/
def sameNum : ir.program.Node → ir.program.Node → Result Bool
  | .Number p, .Number q => ir.program.same_rational p q
  | _, _ => ok false

theorem sameNum_left (nx ny : ir.program.Node) (h : ¬ ∃ r, nx = .Number r) :
    sameNum nx ny = ok false := by
  cases nx <;> cases ny <;> simp_all [sameNum]

theorem sameNum_right (nx ny : ir.program.Node) (h : ¬ ∃ r, ny = .Number r) :
    sameNum nx ny = ok false := by
  cases nx <;> cases ny <;> simp_all [sameNum]

theorem same_number_unfold (program : ir.program.Program) (x y : Usize) (nx ny : ir.program.Node)
    (hx : program.exprs.nodes.val[x.val]? = some nx) (hy : program.exprs.nodes.val[y.val]? = some ny) :
    plan.measures.same_number program x y = sameNum nx ny := by
  have hx' : x.val < program.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hx).1
  have hy' : y.val < program.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hy).1
  have ex : program.exprs.nodes.val[x.val] = nx := by
    rw [List.getElem?_eq_getElem hx'] at hx; exact Option.some.inj hx
  have ey : program.exprs.nodes.val[y.val] = ny := by
    rw [List.getElem?_eq_getElem hy'] at hy; exact Option.some.inj hy
  unfold plan.measures.same_number
  rw [vindex_eq _ _ hx', vindex_eq _ _ hy', ex, ey]
  simp only [Aeneas.Std.bind_ok]
  cases nx <;> cases ny <;> simp [sameNum]

theorem same_number_spec (program : ir.program.Program) (x y : Usize)
    (ex ey : Expr) (hx : ExprRep program.exprs.nodes.val x.val ex)
    (hy : ExprRep program.exprs.nodes.val y.val ey) :
    plan.measures.same_number program x y ⦃ b =>
      b = true ↔ ∃ q, ex = .number q ∧ ey = .number q ⦄ := by
  obtain ⟨nx, hnx⟩ := node_of_rep hx
  obtain ⟨ny, hny⟩ := node_of_rep hy
  rw [same_number_unfold program x y nx ny hnx hny]
  have hxn := node_number hx hnx
  have hyn := node_number hy hny
  by_cases h1 : ∃ r, nx = .Number r
  · by_cases h2 : ∃ r, ny = .Number r
    · obtain ⟨p, rfl⟩ := h1
      obtain ⟨q, rfl⟩ := h2
      obtain ⟨a, rfl⟩ := hxn.mp ⟨p, rfl⟩
      obtain ⟨b, rfl⟩ := hyn.mp ⟨q, rfl⟩
      obtain ⟨p', hp', hvp, hqp⟩ := node_number_value hx hnx
      obtain ⟨q', hq', hvq, hqq⟩ := node_number_value hy hny
      cases hp'
      cases hq'
      simp only [sameNum]
      refine spec_mono (same_rational_spec hvp hvq) ?_
      intro r hr
      rw [hr, Rational.eq_iff hvp hvq]
      change Rational.toQ p = Rational.toQ q ↔ _
      rw [hqp, hqq]
      constructor
      · intro h; exact ⟨a, rfl, by rw [h]⟩
      · rintro ⟨c, h1, h2⟩
        cases h1; cases h2; rfl
    · have : sameNum nx ny = ok false := sameNum_right nx ny h2
      rw [this]
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨c, h3, h4⟩
      exact h2 (hyn.mpr ⟨c, h4⟩)
  · have : sameNum nx ny = ok false := sameNum_left nx ny h1
    rw [this]
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨c, h3, h4⟩
    exact h1 (hxn.mpr ⟨c, h3⟩)

theorem lit_iff (e : Expr) (q : ℚ) : e.lit? = some q ↔ e = .number q := by
  cases e <;> simp [Expr.lit?]

theorem def_rep_of {rp : ir.program.Program} {P : Program} (hrep : ProgramRep rp P) {d : Usize}
    {D : Definition} (hd : P.definitions[d.val]? = some D) :
    ∃ (dr : ir.program.Definition) (h : d.val < rp.definitions.val.length),
      rp.definitions.val[d.val] = dr ∧ DefRep rp.exprs.nodes.val dr D := by
  obtain ⟨a, ha, hR⟩ := meas_forall₂_getElem? hrep.1 d.val D hd
  have hlt : d.val < rp.definitions.val.length := (List.getElem?_eq_some_iff.mp ha).1
  refine ⟨a, hlt, ?_, hR⟩
  rw [List.getElem?_eq_getElem hlt] at ha
  exact Option.some.inj ha

/-- The size of the unit `u` in the table of the measure `m` of the definition `d` is a number
literal. -/
theorem has_const_size_spec (rp : ir.program.Program) (P : Program) (hrep : ProgramRep rp P)
    (d m u : Usize) (D : Definition) (hd : P.definitions[d.val]? = some D) :
    plan.measures.has_const_size rp d m u ⦃ b => b = true ↔ ∃ q, D.constSize m.val u.val = some q ⦄ := by
  obtain ⟨dr, hlt, hdr, hD⟩ := def_rep_of hrep hd
  unfold plan.measures.has_const_size
  rw [vindex_eq _ _ hlt, hdr]
  simp only [Aeneas.Std.bind_ok]
  refine spec_bind (find_size_rep hD m u) ?_
  intro o ho
  rcases ho with ⟨rfl, hn⟩ | ⟨e, ex, rfl, hs, hr⟩
  · simp [Definition.constSize, hn]
  · obtain ⟨n, hn⟩ := node_of_rep hr
    have hlt2 : e.val < rp.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hn).1
    have hnn : rp.exprs.nodes.val[e.val] = n := by
      rw [List.getElem?_eq_getElem hlt2] at hn; exact Option.some.inj hn
    dsimp only
    rw [vindex_eq _ _ hlt2, hnn]
    simp only [Aeneas.Std.bind_ok]
    have key : (∃ q, D.constSize m.val u.val = some q) ↔ ∃ r, n = .Number r := by
      rw [node_number hr hn]
      simp [Definition.constSize, hs, lit_iff]
    cases n <;> simp only [spec_ok]
    · exact iff_of_false (by simp) (fun h => by obtain ⟨r, hr⟩ := key.mp h; cases hr)
    · exact iff_of_true trivial (key.mpr ⟨_, rfl⟩)
    all_goals exact iff_of_false (by simp) (fun h => by obtain ⟨r, hr⟩ := key.mp h; cases hr)

/-- The sizes of the unit `u` in the tables of the measure `m` of two definitions are the same number
literal. -/
theorem same_const_size_spec (rp : ir.program.Program) (P : Program) (hrep : ProgramRep rp P)
    (d e m u : Usize) (D E : Definition) (hd : P.definitions[d.val]? = some D)
    (he : P.definitions[e.val]? = some E) :
    plan.measures.same_const_size rp d e m u ⦃ b => b = true ↔
      ∃ q, D.constSize m.val u.val = some q ∧ E.constSize m.val u.val = some q ⦄ := by
  obtain ⟨dr, hlt, hdr, hD⟩ := def_rep_of hrep hd
  obtain ⟨er, hlt', her, hE⟩ := def_rep_of hrep he
  unfold plan.measures.same_const_size
  rw [vindex_eq _ _ hlt, hdr]
  simp only [Aeneas.Std.bind_ok]
  refine spec_bind (find_size_rep hD m u) ?_
  intro o ho
  rw [vindex_eq _ _ hlt', her]
  simp only [Aeneas.Std.bind_ok]
  refine spec_bind (find_size_rep hE m u) ?_
  intro o1 ho1
  rcases ho with ⟨rfl, hn⟩ | ⟨x, ex, rfl, hs, hx⟩
  · simp [Definition.constSize, hn]
  · rcases ho1 with ⟨rfl, hn1⟩ | ⟨y, ey, rfl, hs1, hy⟩
    · simp [Definition.constSize, hn1]
    · refine spec_mono (same_number_spec rp x y ex ey hx hy) ?_
      intro b hb
      rw [hb]
      simp [Definition.constSize, hs, hs1, lit_iff]

end Lemma.Link.Meas
