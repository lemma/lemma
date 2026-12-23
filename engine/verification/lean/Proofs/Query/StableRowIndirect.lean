module
public import Proofs.Query.StableRowArguments
public import Proofs.Query.StableRowSelection

/-! A bound instance can itself be viable while its projected member is
blocked. Retaining only a bit for each argument loses that distinction. -/

@[expose] public section
namespace Lemma.Ir.Viability
variable {c : Ctx} {A : Annotations} {Φ Ψ : Frame} {l : Nat}
  {D : Definition} {m : MemberDecl} {e : Expr} {i : Instance}

theorem name_receiver (decl : c.prog.definitions[Φ.instance.definition]? = some D)
    (found : D.member l = some m) :
    c.MayInst A ⟨Φ,.name l⟩ i ↔ c.MayInst A ⟨Φ.instance.frame l,m.expr⟩ i := by
  constructor
  · intro out
    cases out with
    | step s reads =>
      cases s with
      | step h =>
        cases h with
        | «name» hd hm read =>
          obtain rfl := Option.some.inj (decl.symm.trans hd)
          obtain rfl := Option.some.inj (found.symm.trans hm)
          exact reads _ List.mem_cons_self _ read
      | keys eq => simp at eq
    | free _ _ hv | split _ _ _ hv => exact ((hv _ rfl).ne_inst i rfl).elim
    | pick hx | pickFree hx => simp [Expr.picksFrom?] at hx
    | unknown he => simp [Place.IsElement] at he
    | changing hb => simp [Expr.bodyOp?] at hb
  · intro out
    refine MayOut.step (M := fun _ => some (.val (.inst i))) (.step (.name decl found rfl) ?_ ?_) ?_
    · simp [Place.IsElement]
    · simp [Expr.bodyOp?]
    · simpa [Ctx.MayInst] using out

theorem bound_receiver (arg : Φ.instance.argument l = some (.pending e Ψ)) :
    c.MayInst A ⟨Φ,.given l none⟩ i ↔ c.MayInst A ⟨Ψ,e⟩ i := by
  constructor
  · intro out
    cases out with
    | step s reads =>
      cases s with
      | step h =>
        cases h with
        | givenBound hb force =>
          obtain rfl := Option.some.inj (arg.symm.trans hb)
          cases force with
          | pending read => exact reads _ List.mem_cons_self _ read
        | givenSupplied hb => rw [arg] at hb; contradiction
      | supplied hb => rw [arg] at hb; contradiction
      | keys eq => simp at eq
    | free _ _ hv | split _ _ _ hv | opened _ _ _ _ hv => exact ((hv _ rfl).ne_inst i rfl).elim
    | pick hx | pickFree hx => simp [Expr.picksFrom?] at hx
    | unknown he => simp [Place.IsElement] at he
    | changing hb => simp [Expr.bodyOp?] at hb
  · intro out
    refine MayOut.step (M := fun _ => some (.val (.inst i)))
      (.step (.givenBound arg (.pending rfl)) ?_ ?_) ?_
    · simp [Place.IsElement]
    · simp [Expr.bodyOp?]
    · simpa [Ctx.MayInst] using out

theorem project_congr {x y : Expr}
    (can : CanValue c A ⟨Φ,x⟩ ↔ CanValue c A ⟨Ψ,y⟩)
    (inst : ∀ i, c.MayInst A ⟨Φ,x⟩ i ↔ c.MayInst A ⟨Ψ,y⟩ i)
    (label : Nat) (ds : Finset Nat) (ty : Ty) :
    CanValue c A ⟨Φ,.project x label ds ty⟩ ↔ CanValue c A ⟨Ψ,.project y label ds ty⟩ := by
  constructor
  · intro possible
    cases possible with
    | strict form => cases form
    | project operand receiver hd hm member =>
      exact .project (can.mp operand) ((inst _).mp receiver) hd hm member
  · intro possible
    cases possible with
    | strict form => cases form
    | project operand receiver hd hm member =>
      exact .project (can.mpr operand) ((inst _).mpr receiver) hd hm member

/-- If an argument can be an application, a formula over argument
viability alone cannot represent a projection out of that argument.
The two environments use the same path and an equally viable argument.
Only the argument of the nested application changes. -/
theorem indirect_not_summary {d f k : Nat} {E : Definition} {a : MemberDecl}
    (decl : c.prog.definitions[d]? = some D) (found : D.member l = some m)
    (given : m.expr = .given l none)
    (inner : c.prog.definitions[f]? = some E) (member : E.member k = some a)
    (arg : a.expr = .given k none) (A : Annotations) (parent : Frame)
    (path : Key) (site g : Nat) (ty : Ty) (s : Bits → Bool) :
    ¬ Summary c A d (.project (.name l) k {f} ty) s := by
  intro summary
  let nested := parent.instance.path ++ [.application site] ++ parent.positions.map .position
  have eq : ∀ x : Expr, s (fun _ => true) = true ↔
      CanValue c A ⟨(Instance.mk f nested [(k,.pending x parent)]).frame k,.given k none⟩ := by
    intro x
    let app := Expr.apply f site [(k,x)]
    let frame := (Instance.mk d path [(l,.pending app parent)]).frame l
    have viable : CanValue c A ⟨parent,app⟩ :=
      .strict trivial (by simp [app,Expr.strictParts,Expr.bodyOp?])
    have env : Environment c A frame.instance (fun _ => true) := by
      intro key
      refine ⟨fun _ => rfl,?_⟩
      intro _ e Ψ h
      by_cases same : l = key
      · subst key
        have h' : some (Thunk.pending app parent) = some (.pending e Ψ) := by
          simpa [frame,Instance.frame,Frame.instance,Instance.argument,Instance.arguments] using h
        cases h'
        exact viable
      · simp [frame,Instance.frame,Frame.instance,Instance.argument,Instance.arguments,same] at h
    have form : Summary c A d (.name l) (fun bits => bits l) :=
      Summary.named decl found (given.symm ▸ Summary.given l none)
    have named := (form frame _ rfl env).mpr rfl
    have recvs : ∀ j, c.MayInst A ⟨frame,.name l⟩ j ↔ c.MayInst A ⟨parent,app⟩ j := by
      intro j
      rw [name_receiver (D := D) (m := m) decl found,given]
      exact bound_receiver
        (by simp [frame,Instance.frame,Frame.instance,Instance.argument,Instance.arguments])
    rw [← summary frame _ rfl env,
      project_congr (iff_of_true named viable) recvs k {f} ty]
    unfold app
    rw [project_call inner member,arg]
    rfl
  obtain ⟨can,blocked⟩ := argument_matters c A f k g nested parent ty
  exact blocked ((eq _).mp ((eq _).mpr can))

end Lemma.Ir.Viability
