module
public import Proofs.Query.StableRowProgram
public import Proofs.Query.ChoiceSeeds

/-! A single viability bit may be shared across all instances of an
expression when it admits a frame-independent certificate. No path is
discarded from the widening graph or from any source key. -/

@[expose] public section
namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {e : Expr} {b : Bool}

def UniformCan (c : Ctx) (A : Annotations) (e : Expr) (b : Bool) : Prop :=
  ∀ Φ, CanValue c A ⟨Φ,e⟩ ↔ b = true

theorem UniformCan.strict (form : e.IsStrictForm) (bits : Expr → Bool)
    (parts : ∀ p ∈ e.strictParts, UniformCan c A p (bits p)) :
    UniformCan c A e (e.strictParts.all bits) := by
  intro Φ
  rw [List.all_eq_true]
  constructor
  · intro can
    cases can with
    | strict _ h => exact fun p hp => (parts p hp Φ).mp (h p hp)
    | _ => cases form
  · exact fun h => .strict form (fun p hp => (parts p hp Φ).mpr (h p hp))

theorem UniformCan.andTwo {x y : Expr} {u v : Bool}
    (left : UniformCan c A x u) (right : UniformCan c A y v) :
    UniformCan c A (.and [x,y]) (u || v) := by
  intro Φ
  rw [Bool.or_eq_true,← left Φ,← right Φ]
  constructor
  · intro can
    cases can with
    | strict form => cases form
    | and mem h =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact .inl h
      · exact .inr h
  · rintro (h | h)
    · exact .and (by simp) h
    · exact .and (by simp) h

/-- The receiver of an application is unique in the accepting world. -/
theorem application_receiver (c : Ctx) (A : Annotations) (Φ : Frame)
    (f site : Nat) (args : List (Nat × Expr)) (i : Instance) :
    c.MayInst A ⟨Φ,.apply f site args⟩ i ↔ i = .mk f
      (Φ.instance.path ++ [.application site] ++ Φ.positions.map .position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ)) := by
  constructor
  · intro out
    cases out with
    | step s =>
      cases s with
      | step h => cases h; rfl
      | keys eq => simp at eq
    | free _ _ hv | split _ _ _ hv => exact ((hv _ rfl).ne_inst i rfl).elim
    | pick hx | pickFree hx => simp [Expr.picksFrom?] at hx
    | unknown he => simp [Place.IsElement] at he
    | changing hb => simp [Expr.bodyOp?] at hb
  · rintro rfl
    refine MayOut.step (M := fun _ => none) (.step (Step.apply (args := args)) ?_ ?_) ?_
    · simp [Place.IsElement]
    · simp [Expr.bodyOp?]
    · simp

/-- Projected calls need only the viability of the requested member in
the environment built from the caller. -/
theorem project_call {f l : Nat} {D : Definition} {m : MemberDecl}
    (decl : c.prog.definitions[f]? = some D) (found : D.member l = some m)
    (Φ : Frame) (site : Nat) (args : List (Nat × Expr)) (ds : Finset Nat) (ty : Ty) :
    CanValue c A ⟨Φ,.project (.apply f site args) l ds ty⟩ ↔
      CanValue c A ⟨(Instance.mk f
        (Φ.instance.path ++ [.application site] ++ Φ.positions.map .position)
        (args.map fun a => (a.1, Thunk.pending a.2 Φ))).frame l,m.expr⟩ := by
  let j := Instance.mk f (Φ.instance.path ++ [.application site] ++ Φ.positions.map .position)
    (args.map fun a => (a.1, Thunk.pending a.2 Φ))
  have receiver := application_receiver c A Φ f site args
  constructor
  · intro can
    cases can with
    | strict form => cases form
    | project _ hj hd hm h =>
      obtain rfl := (receiver _).mp hj
      obtain rfl := Option.some.inj (decl.symm.trans hd)
      obtain rfl := Option.some.inj (found.symm.trans hm)
      exact h
  · intro yes
    exact .project (.strict trivial (by simp [Expr.strictParts,Expr.bodyOp?]))
      ((receiver j).mpr rfl) decl found yes

/-- An application has exactly its own receiver. A frame-independent
summary of its member can therefore be reused at any application site. -/
theorem UniformCan.project {f l : Nat} {D : Definition} {m : MemberDecl}
    (decl : c.prog.definitions[f]? = some D) (found : D.member l = some m)
    (member : UniformCan c A m.expr b) (site : Nat) (args : List (Nat × Expr))
    (ds : Finset Nat) (ty : Ty) :
    UniformCan c A (.project (.apply f site args) l ds ty) b := by
  intro Φ
  exact (project_call decl found Φ site args ds ty).trans (member _)

namespace RowFork
theorem level_summary {n d : Nat} (h : d ≤ n) :
    UniformCan (context n) (annotations n) (body d) true := by
  induction d with
  | zero =>
    intro Φ
    exact ⟨fun _ => rfl,fun _ => .strict trivial (by simp [body,Expr.strictParts,Expr.bodyOp?])⟩
  | succ f ih =>
    have short : f ≤ n := by omega
    have cert : ∀ site, UniformCan (context n) (annotations n) (branch f site) true :=
      fun site => UniformCan.project (m := result (body f)) (level_at short) rfl
        (ih short) site [] {f} flag
    exact (cert 0).andTwo (cert 1)

end RowFork
end Lemma.Ir
