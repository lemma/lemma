module
public import Proofs.Cover.Nodes

/-! The instances that an answer makes. An instance is the root, the result of an application at a
place of the answer, or a row that the request made for a `given` that a place of the answer
reads. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-! ## The instances an answer makes -/

/-- The instance that an application makes in a frame: in the path of the frame, the
application and the positions of the elements that enclose it. -/
def applyInst (f n : Nat) (args : List (Nat × Expr)) (Φ : Frame) : Instance :=
  .mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
    (args.map fun a => (a.1, Thunk.pending a.2 Φ))

/-- The instances that an answer makes: the root; the instance of an application that an entry is
the place of; and a row of the rows that a request supplied for a `given`, in an instance that is
made, where the member has a list of those instances or rows as its type. -/
inductive Made (c : Ctx) (es : List Entry) : Instance → Prop where
  | root : Made c es c.rootInstance
  | apply {e : Entry} {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} (he : e ∈ es)
      (hp : e.place = ⟨Φ, .apply f n args⟩) : Made c es (applyInst f n args Φ)
  | row {e : Entry} {Φ : Frame} {l : Nat} {fb : Option Expr} {dd n j0 : Nat} {D : Definition}
      {m : MemberDecl} (hi : Made c es Φ.instance) (he : e ∈ es) (hp : e.place = ⟨Φ, .given l fb⟩)
      (hb : Φ.instance.argument l = none)
      (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hty : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))
      (hr : c.req (Φ.instance.path ++ [.label l]) = some (.rows n)) (hj : j0 < n) :
      Made c es (.mk dd (Φ.instance.path ++ [.label l, .position (j0 + 1)]) [])

/-! ## The frames of a node have instances of the set -/

/-- The expression of a node is an expression of the occurrences of its root, with no frames. -/
theorem rootNodes_occ (M : Memo) (I : Finset Instance) (ro : Option Nat × Expr × Ann)
    (ν : Expr × Bool × Ann × Finset Frame) (hν : ν ∈ rootNodes M I ro) :
    ∃ o ∈ Expr.occ ro.2.2 ro.2.1, o.1 = ν.1 := by
  have h : (ν.1, ν.2.1, ν.2.2.1) ∈ Expr.occFuel (SizeOf.sizeOf ro.2.1 + 1) false ro.2.2 ro.2.1 := by
    rw [← occS_map M (SizeOf.sizeOf ro.2.1 + 1) (rootFrames I ro.1) false ro.2.2 ro.2.1]
    exact List.mem_map.mpr ⟨ν, hν, rfl⟩
  exact ⟨_, h, rfl⟩

/-! ## The instances of the applications -/

/-- The instances that the application of a node makes of the definition `d`, in the frames of its
scope, as `g` makes them from the name and the arguments of the application and the frame. -/
noncomputable def nodeInsts (g : Nat → List (Nat × Expr) → Frame → Instance) (d : Nat)
    (ν : Expr × Bool × Ann × Finset Frame) : Finset Instance :=
  match ν.1 with
  | .apply f n args => if f = d then ν.2.2.2.image (g n args) else ∅
  | _ => ∅

/-- Every node of every root of the program. -/
noncomputable def allNodes (P : Program) (A : Annotations) (M : Memo)
    (I : Nat → Finset Instance) : List (Expr × Bool × Ann × Finset Frame) :=
  (P.definitions.zipIdx).flatMap fun p => (p.1.rootsOf A p.2).flatMap fun ro =>
    rootNodes M (I p.2) ro

/-- The instances that the applications of `d` in the nodes of a list make. -/
noncomputable def appInsts (g : Nat → List (Nat × Expr) → Frame → Instance) (d : Nat) :
    List (Expr × Bool × Ann × Finset Frame) → Finset Instance
  | [] => ∅
  | ν :: ns => nodeInsts g d ν ∪ appInsts g d ns

theorem mem_appInsts {g : Nat → List (Nat × Expr) → Frame → Instance} {d : Nat} {j : Instance} :
    ∀ ns : List (Expr × Bool × Ann × Finset Frame),
      j ∈ appInsts g d ns ↔ ∃ ν ∈ ns, j ∈ nodeInsts g d ν
  | [] => by simp [appInsts]
  | ν :: ns => by
    rw [appInsts, Finset.mem_union, mem_appInsts ns]
    simp

end BoundProof

end Lemma.Ir
