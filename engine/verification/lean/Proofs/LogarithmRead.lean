module
public import Proofs.Math.Logarithm
public import Proofs.QuerySimStepStrict1
public import Proofs.F1.Answer
public import Proofs.PlacedLaw

/-! The exact argument of a successful natural logarithm in an answer. -/

@[expose] public section

namespace Lemma.Ir

private theorem log_positive {c : Ctx} {Φ : Frame} {u v : Value}
    (result : primOut c Φ .log [u] = some (.val v)) :
    ∃ x : ℚ, 0 < x ∧ u.magnitude = some x := by
  have pos (q : ℚ) (d : Dimension) (hv : view u = some (.num q,d)) : 0 < q := by
    by_contra bad
    have nd : ¬ InDomain .log q 0 := bad
    simp [primOut,Op.apply,hv,approximate,nd,Ctx.raise] at result
  cases u with
  | num x => exact ⟨x,pos x 0 rfl,rfl⟩
  | amt x m =>
    cases m with
    | dimension d => exact ⟨x,pos x d rfl,rfl⟩
    | ratio => simp [primOut,Op.apply,view] at result
  | radical x d => cases x <;> simp [primOut,Op.apply,view,radicalStep,Ctx.raise] at result
  | _ => simp [primOut,Op.apply,view] at result

/-- The argument of a logarithm can be recovered by place, independent of how
many other arguments share its decimal preview. -/
def LogArgument (es : List Entry) (source : Place) : Prop :=
  ∃ a ∈ es, a.place = source ∧ ∃ u q, a.outcome = .val u ∧ 0 < (q : ℚ) ∧
    u.magnitude = some q ∧ Real.exp (Real.log q) = q

private theorem unary_value {c : Ctx} {es : List Entry} {e : Entry} {Φ : Frame}
    {x : Expr} {v : Value} {op : Op} (answer : IsAnswer c es) (mem : e ∈ es)
    (place : e.place = ⟨Φ,.prim op [x]⟩) (value : e.outcome = .val v) :
    e.reads = [⟨Φ,x⟩] ∧ ∃ u, Memo.ofEntries es ⟨Φ,x⟩ = some (.val u) ∧
      primOut c Φ op [u] = some (.val v) := by
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
  have step := step_full answer atIndex
  rw [place,value] at step
  generalize e.reads = rs at step ⊢
  cases step with
  | prim gets out =>
    obtain ⟨vs,rfl,good⟩ := QuerySimStepStrict.strict_val out
    cases vs with
    | nil => cases gets
    | cons u tail =>
      cases gets with
      | cons read rest =>
        cases tail with
        | cons => cases rest
        | nil => exact ⟨rfl,u,read,good⟩

/-- An evaluated logarithm retains its positive argument at its unique direct read.
The exponential of the exact logarithm is that argument in the same frame. -/
theorem logarithm_read {c : Ctx} {es : List Entry} {e : Entry} {Φ : Frame} {x : Expr} {v : Value}
    (answer : IsAnswer c es) (mem : e ∈ es) (place : e.place = ⟨Φ,.prim .log [x]⟩)
    (value : e.outcome = .val v) :
    e.reads = [⟨Φ,x⟩] ∧ LogArgument es ⟨Φ,x⟩ := by
  obtain ⟨reads,u,read,good⟩ := unary_value answer mem place value
  obtain ⟨a,ma,pa,va⟩ := Lemma.F1.ofEntries_mem read
  obtain ⟨q,pos,mag⟩ := log_positive good
  exact ⟨reads,a,ma,pa,u,q,va,pos,mag,Real.exp_log (by exact_mod_cast pos)⟩

/-- Follow named rules in their defining frames. A reference forwards its operand
without applying another operation. -/
inductive LogOrigin (P : Program) : Place → Place → Prop where
  | direct {Φ x} : LogOrigin P ⟨Φ,x⟩ ⟨Φ,.prim .log [x]⟩
  | reference {source} {Φ : Frame} {l D m}
      (defn : P.definitions[Φ.instance.definition]? = some D)
      (member : D.member l = some m)
      (body : LogOrigin P source ⟨Φ.instance.frame l,m.expr⟩) :
      LogOrigin P source ⟨Φ,.name l⟩

theorem LogOrigin.argument {c : Ctx} {es : List Entry} {source target : Place} {v : Value}
    (origin : LogOrigin c.prog source target) (answer : IsAnswer c es)
    (found : Memo.ofEntries es target = some (.val v)) :
    LogArgument es source := by
  induction origin with
  | direct =>
    obtain ⟨e,mem,pos,result⟩ := Lemma.F1.ofEntries_mem found
    exact (logarithm_read answer mem pos result).2
  | reference defn member _ ih =>
    obtain ⟨e,mem,pos,result⟩ := Lemma.F1.ofEntries_mem found
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
    have step := step_full answer atIndex
    rw [pos,result] at step
    generalize e.reads = rs at step
    cases step with
    | «name» hD hm read =>
      cases Option.some.inj (hD.symm.trans defn)
      cases Option.some.inj (hm.symm.trans member)
      exact ih read

/-- A successful exponential whose operand came from a logarithm has the original
operand in the same answer, including through chains of named rules. -/
theorem inverse_argument {c : Ctx} {es : List Entry} {e : Entry} {Φ : Frame}
    {x : Expr} {v : Value} {source : Place}
    (answer : IsAnswer c es) (mem : e ∈ es) (place : e.place = ⟨Φ,.prim .exp [x]⟩)
    (value : e.outcome = .val v) (origin : LogOrigin c.prog source ⟨Φ,x⟩) :
    LogArgument es source := by
  obtain ⟨_,_,read,_⟩ := unary_value answer mem place value
  exact origin.argument answer read

end Lemma.Ir
