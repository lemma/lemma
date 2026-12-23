module
public import Specification.Link.Steps

/-! The room of a program on a machine (`Program.Fits`, `Annotations.Fits`): what follows from it for
the counts of the program, and that a machine of 64 bits has it for every program of the data format. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Ir

/-! ## What bounds the types and the parts of a program -/

theorem Meas.Below.mono {n k : Nat} (hk : n ≤ k) {m : Meas} (h : m.Below n) : m.Below k := by
  cases m with
  | ratio => trivial
  | dimension d => exact fun x hx => (h x hx).trans hk

theorem RangeOf.Below.mono {n k : Nat} (hk : n ≤ k) {r : RangeOf} (h : r.Below n) : r.Below k := by
  cases r with
  | number => trivial
  | measure m => exact Meas.Below.mono hk h

theorem Part.Below.mono {n k : Nat} (hk : n ≤ k) {p : Part} (h : p.Below n) : p.Below k := by
  cases p with
  | measure m => exact Meas.Below.mono hk h
  | _ => trivial

theorem KeyPart.Below.mono {n k : Nat} (hk : n ≤ k) {p : KeyPart} (h : p.Below n) : p.Below k := by
  cases p with
  | plain q => exact Part.Below.mono hk h
  | range q => exact Part.Below.mono hk h

theorem Elem.Below.mono {n k : Nat} (hk : n ≤ k) {e : Elem} (h : e.Below n) : e.Below k := by
  cases e with
  | measure m => exact Meas.Below.mono hk h
  | range r => exact RangeOf.Below.mono hk h
  | inst s => exact fun x hx => (h x hx).trans hk
  | row d => exact le_trans h hk
  | _ => trivial

theorem Ty.Below.mono {n k : Nat} (hk : n ≤ k) {t : Ty} (h : t.Below n) : t.Below k := by
  cases t with
  | elem e => exact Elem.Below.mono hk h
  | list e => exact Elem.Below.mono hk h
  | keyed s ps => exact ⟨fun x hx => (h.1 x hx).trans hk, fun p hp => (h.2 p hp).mono hk⟩

theorem Expr.Below.mono {n k : Nat} (hk : n ≤ k) {e : Expr} (h : e.Below n) : e.Below k := by
  refine ⟨h.1.trans hk, ?_⟩
  have h2 := h.2
  cases e with
  | project x l ds t => exact ⟨fun y hy => (h2.1 y hy).trans hk, h2.2.mono hk⟩
  | choose d bs t => exact Ty.Below.mono hk h2
  | violate g es t => exact Ty.Below.mono hk h2
  | list es t => exact Elem.Below.mono hk h2
  | sum x y t => exact Elem.Below.mono hk h2
  | _ => trivial

theorem finset_below (s : Finset Nat) : ∃ n, ∀ x ∈ s, x ≤ n := ⟨s.sup id, fun _ hx => Finset.le_sup (f := id) hx⟩

theorem Meas.exists_below (m : Meas) : ∃ n, m.Below n := by
  cases m with
  | ratio => exact ⟨0, trivial⟩
  | dimension d => exact finset_below d.support

theorem Part.exists_below (p : Part) : ∃ n, p.Below n := by
  cases p with
  | measure m => exact m.exists_below
  | _ => exact ⟨0, trivial⟩

theorem KeyPart.exists_below (p : KeyPart) : ∃ n, p.Below n := by
  cases p with
  | plain q => exact q.exists_below
  | range q => exact q.exists_below

theorem Elem.exists_below (e : Elem) : ∃ n, e.Below n := by
  cases e with
  | measure m => exact m.exists_below
  | range r =>
    cases r with
    | number => exact ⟨0, trivial⟩
    | measure m => exact m.exists_below
  | inst s => exact finset_below s
  | row d => exact ⟨d, le_rfl⟩
  | _ => exact ⟨0, trivial⟩

/-- A property that holds from some number on for each item of a list holds from one number on for
all of them. -/
theorem exists_for_all {α : Type} {p : Nat → α → Prop} (mono : ∀ n k x, n ≤ k → p n x → p k x) :
    ∀ l : List α, (∀ x ∈ l, ∃ n, p n x) → ∃ n, ∀ x ∈ l, p n x
  | [], _ => ⟨0, by simp⟩
  | x :: l, h => by
    obtain ⟨a, ha⟩ := h x (by simp)
    obtain ⟨b, hb⟩ := exists_for_all mono l fun y hy => h y (by simp [hy])
    refine ⟨max a b, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact mono _ _ _ (Nat.le_max_left _ _) ha
    · exact mono _ _ _ (Nat.le_max_right _ _) (hb y hy)

theorem Ty.exists_below (t : Ty) : ∃ n, t.Below n := by
  cases t with
  | elem e => exact e.exists_below
  | list e => exact e.exists_below
  | keyed s ps =>
    obtain ⟨a, ha⟩ := finset_below s
    obtain ⟨b, hb⟩ := exists_for_all (p := fun n q => KeyPart.Below n q) (fun _ _ _ hk h => h.mono hk) ps
      fun q _ => q.exists_below
    exact ⟨max a b, fun x hx => (ha x hx).trans (Nat.le_max_left _ _),
      fun q hq => (hb q hq).mono (Nat.le_max_right _ _)⟩

theorem Expr.exists_below (e : Expr) : ∃ n, e.Below n := by
  have lift : ∀ {p : Prop} {n : Nat}, p → ∃ k, n ≤ k ∧ p := fun h => ⟨_, le_rfl, h⟩
  cases e with
  | project x l ds t =>
    obtain ⟨a, ha⟩ := finset_below ds
    obtain ⟨b, hb⟩ := t.exists_below
    refine ⟨max (Expr.project x l ds t).parts.length (max a b), Nat.le_max_left _ _,
      fun y hy => ?_, hb.mono ?_⟩
    · have := ha y hy; omega
    · omega
  | choose d bs t =>
    obtain ⟨b, hb⟩ := t.exists_below
    exact ⟨max (Expr.choose d bs t).parts.length b, Nat.le_max_left _ _, hb.mono (Nat.le_max_right _ _)⟩
  | violate g es t =>
    obtain ⟨b, hb⟩ := t.exists_below
    exact ⟨max (Expr.violate g es t).parts.length b, Nat.le_max_left _ _, hb.mono (Nat.le_max_right _ _)⟩
  | list es t =>
    obtain ⟨b, hb⟩ := t.exists_below
    exact ⟨max (Expr.list es t).parts.length b, Nat.le_max_left _ _, hb.mono (Nat.le_max_right _ _)⟩
  | sum x y t =>
    obtain ⟨b, hb⟩ := t.exists_below
    exact ⟨max (Expr.sum x y t).parts.length b, Nat.le_max_left _ _, hb.mono (Nat.le_max_right _ _)⟩
  | _ => exact ⟨_, le_rfl, trivial⟩

/-- `Program.largest` bounds the types and the parts of a program of the data format. -/
theorem Program.largest_spec {P : Program} (h : P.Counted) :
    2 ≤ P.largest ∧ (∀ D ∈ P.definitions, ∀ m ∈ D.members, m.ty.Below P.largest) ∧
      ∀ e, P.HasExpr e → e.Below P.largest := by
  obtain ⟨es, all, -⟩ := h.2.2.2.2.2.2.2
  obtain ⟨a, ha⟩ := exists_for_all (p := fun n (D : Definition) => ∀ m ∈ D.members, m.ty.Below n)
    (fun _ _ _ hk h m hm => (h m hm).mono hk) P.definitions fun D _ =>
      exists_for_all (p := fun n (m : MemberDecl) => m.ty.Below n) (fun _ _ _ hk h => h.mono hk)
        D.members fun m _ => m.ty.exists_below
  obtain ⟨b, hb⟩ := exists_for_all (p := fun n e => Expr.Below n e) (fun _ _ _ hk h => h.mono hk) es
    fun e _ => e.exists_below
  exact Nat.sInf_mem (s := {n | 2 ≤ n ∧ (∀ D ∈ P.definitions, ∀ m ∈ D.members, m.ty.Below n) ∧
    ∀ e, P.HasExpr e → e.Below n}) ⟨max 2 (max a b), Nat.le_max_left _ _,
      fun D hD m hm => (ha D hD m hm).mono (by omega), fun e he => (hb e (all e he)).mono (by omega)⟩

theorem Program.largest_le {P : Program} {n : Nat} (two : 2 ≤ n)
    (types : ∀ D ∈ P.definitions, ∀ m ∈ D.members, m.ty.Below n)
    (exprs : ∀ e, P.HasExpr e → e.Below n) : P.largest ≤ n :=
  Nat.sInf_le ⟨two, types, exprs⟩

/-- There is a list of the expressions of a program of the data format as long as their number. -/
theorem Program.expressions_spec {P : Program} (h : P.Counted) :
    ∃ es : List Expr, (∀ e, P.HasExpr e → e ∈ es) ∧ es.length ≤ P.expressions := by
  obtain ⟨es, all, -⟩ := h.2.2.2.2.2.2.2
  exact Nat.sInf_mem (s := {n | ∃ es : List Expr, (∀ e, P.HasExpr e → e ∈ es) ∧ es.length ≤ n})
    ⟨es.length, es, all, le_rfl⟩

theorem Program.expressions_le {P : Program} {es : List Expr} (all : ∀ e, P.HasExpr e → e ∈ es) :
    P.expressions ≤ es.length := Nat.sInf_le ⟨es, all, le_rfl⟩

/-! ## The room -/

/-- The items of a program that a machine has room for, 64 times, are within its indices. -/
theorem Program.Fits.items {P : Program} (h : P.Fits) :
    64 * (P.definitions.length + 2 * P.measures.length + P.memberCount + P.tableCount +
      P.rowCount + P.expressions + 2 * P.largest) ≤ Usize.max := by
  have h1 := h.1
  rw [Lemma.Link.wordLimit_usize] at h1
  unfold Program.size at h1
  omega

theorem nodeLimit_room : 64 * nodeLimit ≤ Usize.max + 1 ∧ nodeLimit ≤ nameLimit := by
  refine ⟨?_, Nat.min_le_left _ _⟩
  have : nodeLimit ≤ wordLimit / 64 := Nat.min_le_right _ _
  rw [Lemma.Link.wordLimit_usize] at this
  omega

theorem nodeLimit_large : 2 ^ 26 ≤ nodeLimit := by
  unfold nodeLimit wordLimit nameLimit
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num

/-- A number of the data format within a 64th of the indices is below the limit of the nodes. -/
theorem lt_nodeLimit {n : Nat} (hn : n < nameLimit) (hr : 64 * n ≤ Usize.max) : n < nodeLimit := by
  have h := Lemma.Link.wordLimit_usize
  have hd : wordLimit % 64 = 0 := by
    unfold wordLimit
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  unfold nodeLimit
  omega

theorem Annotations.Fits.representable {P : Program} {A : Annotations} (h : Annotations.Fits P A) :
    Annotations.Representable P A := ⟨h.1, lt_of_lt_of_le h.2.1 nodeLimit_room.2, h.2.2⟩

theorem Ctx.Fits.representable {c : Ctx} (h : c.Fits) : c.Representable :=
  ⟨h.1.2, h.2.1.representable, h.2.2⟩

/-- The parts of an expression of a program that a machine has room for. -/
theorem Program.Fits.parts {P : Program} (h : P.Fits) {e : Expr} (he : P.HasExpr e) :
    128 * e.parts.length ≤ Usize.max := by
  have h1 := h.items
  have h2 := ((Program.largest_spec h.2.2.1).2.2 e he).1
  omega

end Lemma.Ir

namespace Lemma.Link

open Lemma.Ir

/-- A machine that has room for a program has the room for its measures. -/
theorem MeasureRoom.of_fits {P : Program} (h : P.Fits) : MeasureRoom P := by
  have := h.items
  unfold MeasureRoom
  omega

/-- A machine that has room for a program has the room for its expressions. -/
theorem ExprRoom.of_fits {P : Program} (h : P.Fits) : ExprRoom P := by
  have h1 := h.items
  have h2 := partRoom_eq
  obtain ⟨es, all, count⟩ := Program.expressions_spec h.2.2.1
  have total := h.1
  rw [wordLimit_usize] at total
  unfold Program.size at total
  exact ⟨fun e he => by have := h.parts he; omega, ⟨es, all, by omega⟩, by omega⟩

theorem StepInput.of_fits {c : Ctx} (h : c.Fits) : StepInput c :=
  ⟨h.1.2, h.2.1, h.2.2, .of_fits h.1, .of_fits h.1⟩

/-- The names up to `n` are below the limit of the measures of a dimension and of the definitions of a
set. -/
def LabelRoom (n : Nat) : Prop := ∀ k, k ≤ n → k < nameLimit → k < measureLimit

/-- The measures and the definitions that a program names are labels that the machine has room for. -/
theorem LabelRoom.of_fits {P : Program} (h : P.Fits) : LabelRoom P.largest := by
  intro k hk hn
  have := h.items
  exact lt_measureLimit hn (by omega)

end Lemma.Link
