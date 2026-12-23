module
public import Proofs.Query.StableRowSummary

/-! A member can depend on its arguments without depending on its path.
These certificates compose across direct applications. -/

@[expose] public section
namespace Lemma.Ir

namespace Viability
abbrev Bits := Nat → Bool

/-- An unbound given, like a ready argument, is viable. -/
def Environment (c : Ctx) (A : Annotations) (i : Instance) (bits : Bits) : Prop :=
  ∀ l, (∀ e Φ, i.argument l = some (.pending e Φ) → CanValue c A ⟨Φ,e⟩) ↔ bits l = true

/-- The semantics of a Boolean formula parameterized by the argument bits. -/
def Summary (c : Ctx) (A : Annotations) (d : Nat) (e : Expr) (s : Bits → Bool) : Prop :=
  ∀ Φ bits, Φ.instance.definition = d → Environment c A Φ.instance bits →
    (CanValue c A ⟨Φ,e⟩ ↔ s bits = true)

variable {c : Ctx} {A : Annotations} {d f l : Nat} {e : Expr} {s : Bits → Bool}
  {D : Definition} {m : MemberDecl}

theorem Summary.constant {b : Bool} (can : UniformCan c A e b) :
    Summary c A d e (fun _ => b) := fun Φ _ _ _ => can Φ

theorem Summary.given (l : Nat) (fb : Option Expr) :
    Summary c A d (.given l fb) (fun bits => bits l) := by
  intro Φ bits _ env
  rw [← env l]
  constructor
  · intro can
    cases can with
    | strict form => cases form
    | given h => exact h
  · exact .given

theorem Summary.named (decl : c.prog.definitions[d]? = some D)
    (found : D.member l = some m) (member : Summary c A d m.expr s) :
    Summary c A d (.name l) s := by
  intro Φ bits defn env
  rw [← member (Φ.instance.frame l) bits defn env]
  rw [← defn] at decl
  constructor
  · intro can
    cases can with
    | strict form => cases form
    | «name» h => exact h D m decl found
  · intro can
    apply CanValueFor.name
    intro E a hd hm
    obtain rfl := Option.some.inj (decl.symm.trans hd)
    obtain rfl := Option.some.inj (found.symm.trans hm)
    exact can

/-- Supply the argument formulas as inputs to the callee. The lookup
uses the same first matching label as the instance constructor. -/
def inputs (args : List (Nat × Expr)) (values : Expr → Bits → Bool) (bits : Bits) : Bits :=
  fun l => ((args.find? (·.1 = l)).map (fun p => values p.2 bits)).getD true

theorem Summary.call (decl : c.prog.definitions[f]? = some D)
    (found : D.member l = some m) (member : Summary c A f m.expr s)
    (site : Nat) (args : List (Nat × Expr)) (values : Expr → Bits → Bool)
    (parts : ∀ a ∈ args, Summary c A d a.2 (values a.2)) (ds : Finset Nat) (ty : Ty) :
    Summary c A d (.project (.apply f site args) l ds ty)
      (fun bits => s (inputs args values bits)) := by
  intro Φ bits defn env
  rw [project_call decl found]
  refine member _ _ rfl ?_
  intro key
  simp only [Instance.frame,Frame.instance,Instance.argument,Instance.arguments,List.find?_map,
    Function.comp_def,Option.map_map,inputs]
  cases h : args.find? (·.1 = key) with
  | none => simp
  | some a =>
    simpa using parts a (List.mem_of_find?_eq_some h) Φ bits defn env

theorem Summary.strict (form : e.IsStrictForm) (values : Expr → Bits → Bool)
    (parts : ∀ p ∈ e.strictParts, Summary c A d p (values p)) :
    Summary c A d e (fun bits => e.strictParts.all (fun p => values p bits)) := by
  intro Φ bits defn env
  rw [List.all_eq_true]
  constructor
  · intro can
    cases can with
    | strict _ h => exact fun p hp => (parts p hp Φ bits defn env).mp (h p hp)
    | _ => cases form
  · exact fun h => .strict form (fun p hp => (parts p hp Φ bits defn env).mpr (h p hp))

end Viability
end Lemma.Ir
