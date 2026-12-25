module
public import Proofs.Query.SelectedClosure
public import Proofs.Query.ViableRegressions
public import Proofs.QueryPinned
public import Proofs.QueryRequired

@[expose] public section

namespace Lemma.Ir

open RequiredRule

variable {c t : Ctx} {A : Annotations} {π : Place} {R T : Place → Instance → Prop}

/-- Viability depends on the program and the receivers of projections in
the rule dependency closure. No other request data enters the derivation. -/
theorem CanValueFor.transfer (can : CanValueFor c R π)
    (prog : t.prog = c.prog) {F : Place → Prop} (root : F π)
    (closed : ∀ {p q}, F p → Needs c R p q → F q)
    (receivers : ∀ {Φ e l ds ty j}, F ⟨Φ,.project e l ds ty⟩ →
      R ⟨Φ,e⟩ j → T ⟨Φ,e⟩ j) : CanValueFor t T π := by
  induction can using CanValueFor.rec
    (motive_2 := fun Φ bs d _ => F ⟨Φ,d⟩ →
      (∀ b ∈ bs, F ⟨Φ,b.1⟩ ∧ F ⟨Φ,b.2⟩) → CanChooseFor t T Φ bs d) with
  | given _ ih => exact .given fun e Ψ h => ih e Ψ h (closed root (.bound h))
  | «name» _ ih =>
    refine .name fun D m hd hm => ?_
    rw [prog] at hd
    exact ih D m hd hm (closed root (.name hd hm))
  | binder _ ih => exact .binder fun e Ψ h nz => ih e Ψ h nz (closed root (.binder h nz))
  | strict form _ ih => exact .strict form fun p hp => ih p hp (closed root (.strict hp))
  | andNone => exact .andNone
  | orNone => exact .orNone
  | and hp _ ih => exact .and hp (ih (closed root (.and hp)))
  | or hp _ ih => exact .or hp (ih (closed root (.or hp)))
  | choose _ ih =>
    refine .choose (ih (closed root (.choose (.inl rfl))) ?_)
    intro b hb
    have mem := List.mem_reverse.mp hb
    exact ⟨closed root (.choose (.inr ⟨b,mem,.inl rfl⟩)),
      closed root (.choose (.inr ⟨b,mem,.inr rfl⟩))⟩
  | project _ hj hd hm _ op member =>
    exact .project (op (closed root .operand)) (receivers root hj) (by rw [prog]; exact hd)
      hm (member (closed root (.member hj hd hm)))
  | default _ ih d _ => exact .default (ih d)
  | body _ _ cond body _ pairs =>
    obtain ⟨hc,hb⟩ := pairs _ List.mem_cons_self
    exact .body (cond hc) (body hb)
  | rest _ _ cond rest d pairs =>
    exact .rest (cond (pairs _ List.mem_cons_self).1)
      (rest d fun b hb => pairs b (List.mem_cons_of_mem _ hb))

/-- The solver can retain the current context as long as it still uses
accepting receivers. Those receivers themselves disregard the request. -/
theorem canValue_accepting_ctx (c : Ctx) (A : Annotations) (π : Place) :
    CanValue (c.accepting A).ctx A π ↔ CanValue c A π := by
  have eq : (c.accepting A).ctx.MayInst A = c.MayInst A := by
    unfold Ctx.MayInst
    rw [Ctx.accepting_congr (c := c) (c' := (c.accepting A).ctx) rfl rfl rfl]
  unfold CanValue
  rw [eq]
  constructor <;> intro can <;>
    exact can.transfer rfl (F := fun _ => True) trivial (fun _ _ => trivial) (fun _ h => h)

/-- If there are no projections in a closed group of places, viability
does not inspect a receiver table. This includes nested rules and choices. -/
theorem canValue_without_projections {F : Place → Prop} (root : F π)
    (closed : ∀ {p q}, F p → Needs c R p q → F q)
    (plain : ∀ {Φ e l ds ty}, ¬ F ⟨Φ,.project e l ds ty⟩) :
    CanValueFor c R π ↔ CanValueFor c T π := by
  constructor
  · intro h
    exact h.transfer rfl root closed fun project _ => (plain project).elim
  · intro h
    refine h.transfer rfl root ?_ fun project _ => (plain project).elim
    intro p q hp read
    apply closed hp
    cases read with
    | bound arg => exact .bound arg
    | «name» hd hm => exact .name hd hm
    | binder ht hj => exact .binder ht hj
    | and mem => exact .and mem
    | or mem => exact .or mem
    | choose mem => exact .choose mem
    | strict mem => exact .strict mem
    | operand | member => exact (plain hp).elim

variable {Φ : Frame} {D : Definition} {m : MemberDecl} {l : Nat}

/-- An accepting request can make an unbound Boolean input true. A choice
guarded by that name can therefore expose the current instance. -/
theorem accepting_self_choice {d : Expr} {ty : Ty} {fb : Option Expr}
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l fb)
    (boolean : m.ty = .elem .boolean) (free : Φ.instance.argument l = none) :
    c.MayInst A ⟨Φ,.choose d [(.name l,.self)] ty⟩ Φ.instance := by
  let w := c.accepting A
  have opened : MayOut w ⟨Φ.instance.frame l,m.expr⟩ (.val (.bool true)) := by
    rw [input]
    refine .opened free definition member (.inl ⟨free,D,m,definition,member,?_,?_⟩) ?_
    · rw [input]; trivial
    · rw [boolean]; trivial
    · intro v eq
      cases eq
      exact .scalar (by simp [view])
  have test : MayOut w ⟨Φ,.name l⟩ (.val (.bool true)) := by
    refine .step (.step (M := fun _ => some (.val (.bool true))) (.name definition member rfl)
      (by simp [Place.IsElement]) (by simp [Expr.bodyOp?])) ?_
    simp only [List.mem_singleton,Option.some.injEq]
    rintro r rfl o rfl
    exact opened
  have self : MayOut w ⟨Φ,.self⟩ (.val (.inst Φ.instance)) :=
    .step (.step (M := fun _ => none) .self (by simp [Place.IsElement])
      (by simp [Expr.bodyOp?])) (by simp)
  let M : Memo := fun p => match p.expr with
    | .self => some (.val (.inst Φ.instance))
    | _ => some (.val (.bool true))
  refine MayOut.step (.step (M := M) (.choose (.isTrue rfl rfl))
    (by simp [Place.IsElement]) (by simp [Expr.bodyOp?])) ?_
  intro r hr o ho
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · cases ho
    exact test
  · cases ho
    exact self

/-- A projection can have an accepting receiver and no widening receiver.
Here the supplied guard selects a final violation in the actual answer.
A different accepted request can select the instance instead. -/
theorem projection_receiver_gap {d : Expr} {ty result : Ty} {fb : Option Expr}
    {es : List Entry} {entry : Entry} {label : Nat} {field : MemberDecl} {ds : Finset Nat}
    (setup : Setup c A) (law : TotalLaw c es) (present : entry ∈ es)
    (location : entry.place = ⟨Φ,.choose d [(.name l,.self)] ty⟩)
    (fixed : ¬ entry.outcome.HasPresent) (failed : entry.outcome.NoValue)
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l fb)
    (boolean : m.ty = .elem .boolean) (free : Φ.instance.argument l = none)
    (target : D.member label = some field)
    (can : CanValue c A ⟨Φ.instance.frame label,field.expr⟩) :
    let projection := Expr.project (.choose d [(.name l,.self)] ty) label ds result
    CanValue c A ⟨Φ,projection⟩ ∧
      ¬ CanValueFor c (fun p j => MayOut (c.widening A) p (.val (.inst j))) ⟨Φ,projection⟩ := by
  have guard : CanValue c A ⟨Φ,.name l⟩ := by
    refine .name fun D' m' hd hm => ?_
    cases definition.symm.trans hd
    cases member.symm.trans hm
    rw [input]
    exact .given fun _ _ arg => by cases free.symm.trans arg
  have self : CanValue c A ⟨Φ,.self⟩ := .strict (by trivial) (by simp [Expr.strictParts,Expr.bodyOp?])
  have receiver := accepting_self_choice (A := A) (d := d) (ty := ty)
    definition member input boolean free
  refine ⟨.project (.choose (.body guard self)) receiver definition target can,?_⟩
  intro wide
  cases wide with
  | strict form => cases form
  | project _ hj _ _ _ =>
    rw [← location] at hj
    exact failed _ (pinned_total setup law present fixed _ hj).symm

/-- Under a strict parent a missing sibling can still contribute a pending
source. Dropping the projection receiver changes selection for that key. -/
theorem selected_projection_gap {x projection : Expr} {key : Key}
    (gap : CanValue c A ⟨Φ,projection⟩ ∧ ¬ CanValueFor c R ⟨Φ,projection⟩)
    (sibling : CanValue c A ⟨Φ,x⟩)
    (source : SourceDemand c A ⟨Φ,.prim .add [x,projection]⟩ key) :
    SelectedDemand c A ⟨Φ,.prim .add [x,projection]⟩ key ∧
      ¬ CanValueFor c R ⟨Φ,.prim .add [x,projection]⟩ := by
  refine ⟨⟨⟨source,.inl rfl⟩,(canValue_accepting_ctx c A _).mpr ?_,?_⟩,?_⟩
  · refine .strict (by trivial) ?_
    intro p hp
    simp [Expr.strictParts] at hp
    rcases hp with rfl | rfl
    · exact sibling
    · exact gap.1
  · intro Ψ d test body ty eq
    cases eq
  · exact fun wide => gap.2 (wide.prim_arg (by simp))

end Lemma.Ir
