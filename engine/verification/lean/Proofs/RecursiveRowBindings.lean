module
public import Proofs.ListRestorationRows
public import Proofs.RecursiveRowAdmission

/-! A recursive edge names a member in the immediate owner. The named
member may compute any admitted expression. The child sees only the
captured name, even when that member is itself a bound input. -/

@[expose] public section

namespace Lemma.Ir.RecursiveRows

/-- Assignments stored on a list declaration, in written order. -/
abbrev Wiring := Nat → Nat → List (Nat × Nat)

def names (w : Wiring) : Bindings :=
  fun d l => (w d l).map fun a => (a.1, Expr.name a.2)

def Checked (P : Program) (w : Wiring) : Prop :=
  ∀ d l, w d l ≠ [] → ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧
    m.ty = .list (.row d) ∧ m.expr.IsGiven ∧ ((w d l).map Prod.fst).Nodup ∧
    ∀ a ∈ w d l, a.1 ∉ D.key ∧ ∃ t, D.member a.1 = some t ∧ t.expr.IsGiven ∧
      (∀ r, t.ty ≠ .list (.row r)) ∧ P.memberTy d a.2 = some t.ty ∧ Ty.WF P d t.ty

variable {P : Program} {A : Annotations} {w : Wiring} {d l x y : Nat}

theorem name_scope {Γ Δ : Scope} {e : Expr} (h : P.InScope Γ (.name y) Δ e) :
    Δ = Γ ∧ e = .name y := by
  generalize he : Expr.name y = subject at h
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | part _ _ mem ih =>
    obtain ⟨rfl, rfl⟩ := ih he
    simp [← he, Expr.parts] at mem
  | operand _ hb ih | body _ hb _ ih =>
    obtain ⟨rfl, rfl⟩ := ih he
    simp [← he, Expr.bodyOp?] at hb

theorem checked_admits (ok : Checked P w) : Admitted P A (names w) := by
  intro d l nonempty
  obtain ⟨D,m,hd,hm,ht,hg,unique,each⟩ := ok d l (by simpa [names] using nonempty)
  refine ⟨D,m,hd,hm,ht,hg,by simpa [names, Function.comp_def] using unique, ?_⟩
  intro a ha
  obtain ⟨⟨field,owner⟩,mem,rfl⟩ := List.mem_map.mp ha
  obtain ⟨key,t,member,given,ordinary,source,wf⟩ := each _ mem
  refine ⟨key,t,member,given,ordinary,?_,.name source wf,?_⟩
  · intro Δ e occ
    obtain ⟨rfl,rfl⟩ := name_scope occ
    simpa [Program.NameOk] using Option.isSome_of_eq_some source
  · intro Γ f n args occ
    cases (name_scope occ).2

/-- All positions capture one owner frame, but distinct rows have disjoint
input paths. The same binding on the next generation captures a new frame. -/
theorem sibling_capture {c : Ctx} {i : Instance} {a b : Nat} (ok : Checked c.prog w)
    (mem : (x,y) ∈ w i.definition l) (diff : a ≠ b) :
    (child (names w) i l a).argument x = some (.pending (.name y) (i.frame l)) ∧
    (child (names w) i l b).argument x = some (.pending (.name y) (i.frame l)) ∧
    (child (names w) i l a).path ++ [.label x] ≠ (child (names w) i l b).path ++ [.label x] ∧
    (child (names w) i l a).frame l ≠ (child (names w) i l b).frame l := by
  have found : (x,Expr.name y) ∈ names w i.definition l :=
    List.mem_map.mpr ⟨(x,y),mem,rfl⟩
  have valid := checked_admits (A := c.ann) ok
  refine ⟨binding valid found, binding valid found, sibling_inputs diff, ?_⟩
  simp [Instance.frame, child, diff]

end Lemma.Ir.RecursiveRows
