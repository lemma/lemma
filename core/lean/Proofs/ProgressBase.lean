module
public import Proofs.ProgressSpec
public import Proofs.ReadsSupExists

/-! Progress (theorem 2): the environment of a step and what every case uses of it.

`PEnvB` bundles what the existence of the step of a framed place has: the plan and the request, the
facts about the order (`ReadsLowerSpec`), a memo of typed outcomes of framed places that is none
outside the places below the place and has an outcome for every framed place below it. `PEnv` adds
that the outcomes of the memo obey the rule, of which only the walk to the instance at a path uses a
part (`givenSupplied`, `WalkRules` of `Proofs/ProgressGiven.lean`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The environment of a step without the rules of the memo: every case but the supplied value of a
`given` needs no more. -/
structure PEnvB (c : Ctx) (A : Annotations) (L : Limits) (Lower : Place → Place → Prop) (Fr : Place → Prop) (Inv : Memo → Place → Prop)
    (π : Place) (M : Memo) : Prop where
  setup : Setup c A L
  spec : ReadsLowerSpec c A Lower Fr Inv
  inv : Inv M π
  minv : ∀ π' o, M π' = some o → Inv M π'
  memo : MemoOk c A Lower π M
  defd : ∀ π', FramedG c A π' → Fr π' → Lower π' π → ∃ o, M π' = some o
  memoFr : ∀ π' o, M π' = some o → Fr π'

/-- The environment of a step: `PEnvB`, and every outcome of the memo obeys the rule of its place. -/
structure PEnv (c : Ctx) (A : Annotations) (L : Limits) (Lower : Place → Place → Prop) (Fr : Place → Prop) (Inv : Memo → Place → Prop)
    (π : Place) (M : Memo) : Prop extends PEnvB c A L Lower Fr Inv π M where
  rules : ∀ π' o, M π' = some o → ∃ rs, Step c M π' rs o

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

/-- The outcome of a framed place below the place: it has one, framed and typed. -/
theorem PEnvB.get (E : PEnvB c A L Lower Fr Inv π M) {r : Place} (hg : FramedG c A r) (hf : Fr r) (hl : Lower r π) :
    ∃ o, M r = some o ∧ OkO c A r o := by
  obtain ⟨o, ho⟩ := E.defd r hg hf hl
  exact ⟨o, ho, (E.memo.2 r o ho).2⟩

/-- The outcome of a place is typed by every typing of its expression. -/
def OutTy (c : Ctx) (A : Annotations) (Φ : Frame) (d : Nat) (Γ : Scope) (ns : List Nat) (p : Expr)
    (o : Outcome) : Prop :=
  ∀ (pa : Ann) (T : Ty), Occ c.prog A d Γ ns p pa → Typed c.prog Γ p T →
    OutcomeTy c.prog A Φ T pa.length o

theorem zip_mem' {α β : Type} {x : α} {l : List α} {l' : List β} (hx : x ∈ l)
    (hl : l.length = l'.length) : ∃ y, (x, y) ∈ l.zip l' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨l'[i]'(by omega), List.mem_iff_getElem.2 ⟨i, ?_, ?_⟩⟩
  · simp [List.length_zip]; omega
  · simp

/-- A part of a typed expression that has no body and is no `given` is a typed place in the same
frame and scope. -/
theorem part_at {Φ : Frame} {e p : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty}
    (hS : Setup c A L) (h : At c A Φ e d Γ ns a T) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hp : p ∈ e.parts) : ∃ (pa : Ann) (Tp : Ty), At c A Φ p d Γ ns pa Tp := by
  obtain ⟨hF, hocc, ht⟩ := h
  obtain ⟨F, b, hLg⟩ := infra.occLong c A L d Γ ns e a hS hocc
  cases hLg with
  | node hlen _ _ =>
    obtain ⟨pa, hpa⟩ := zip_mem' hp hlen.symm
    obtain ⟨T', -, hP⟩ := Typed.principal ht
    obtain ⟨Tp, hTp⟩ := parts_typed hP hn hg hp
    exact ⟨pa, Tp, hF, Occ.part hocc hpa hn hg, hTp⟩

/-- The operand of an operator with a body is a typed place in the same frame and scope. -/
theorem operand_at {Φ : Frame} {e l b : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    {T : Ty} (hS : Setup c A L) (h : At c A Φ e d Γ ns a T) (hb : e.bodyOp? = some (l, b)) :
    ∃ (al ab : Ann) (E : Elem), a.parts = [al, ab] ∧ At c A Φ l d Γ ns al (.list E) := by
  obtain ⟨hF, hocc, ht⟩ := h
  obtain ⟨F, b', hLg⟩ := infra.occLong c A L d Γ ns e a hS hocc
  cases hLg with
  | node hlen _ _ =>
    have hparts := Expr.parts_of_bodyOp hb
    rw [hparts] at hlen
    obtain ⟨al, ab, hpa⟩ : ∃ al ab, a.parts = [al, ab] := by
      match hh : a.parts, hlen with
      | [al, ab], _ => exact ⟨al, ab, rfl⟩
    obtain ⟨T', -, hP⟩ := Typed.principal ht
    obtain ⟨E0, T0, hl, -⟩ := bodyOp_typed hP hb
    exact ⟨al, ab, E0, hpa, hF, Occ.operand hocc hb hpa, hl⟩

/-- The outcome of a part: it is typed by every typing of the part. -/
theorem PEnvB.part_get (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e p : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hna : ∀ f n args, e ≠ .apply f n args)
    (hp : p ∈ e.parts) :
    ∃ o, M ⟨Φ, p⟩ = some o ∧ OutTy c A Φ d Γ ns p o := by
  obtain ⟨pa, Tp, hat⟩ := part_at E.setup h hn hg hp
  have hl : Lower ⟨Φ, p⟩ π ∧ Fr ⟨Φ, p⟩ := by subst hπ; exact E.spec.part Φ e p d Γ ns a T M E.inv E.minv h hn hg hna hp
  obtain ⟨o, ho, hok⟩ := E.get (FramedG.of_typed ⟨d, Γ, pa, ns, hat.1, hat.2.1, Tp, hat.2.2⟩) hl.2 hl.1
  exact ⟨o, ho, fun pa' T' hocc' ht' => hok.1 d Γ pa' ns T' hat.1 hocc' ht'⟩

/-- The outcomes of the parts, as a function. -/
theorem PEnvB.parts_out (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hna : ∀ f n args, e ≠ .apply f n args) :
    ∃ out : Expr → Outcome, ∀ p ∈ e.parts, M ⟨Φ, p⟩ = some (out p) ∧ OutTy c A Φ d Γ ns p (out p) := by
  have : Nonempty Outcome := ⟨.val (.bool true)⟩
  have key : ∀ p, ∃ o, p ∈ e.parts → M ⟨Φ, p⟩ = some o ∧ OutTy c A Φ d Γ ns p o := by
    intro p
    by_cases hp : p ∈ e.parts
    · obtain ⟨o, ho, hty⟩ := E.part_get hπ h hn hg hna hp
      exact ⟨o, fun _ => ⟨ho, hty⟩⟩
    · exact ⟨.val (.bool true), fun h' => absurd h' hp⟩
  choose out hout using key
  exact ⟨out, hout⟩

/-- A list of places each with an outcome in the memo are read. -/
theorem gets_map {Φ : Frame} {es : List Expr} {out : Expr → Outcome}
    (h : ∀ p ∈ es, M ⟨Φ, p⟩ = some (out p)) :
    Gets M (es.map fun e => (⟨Φ, e⟩ : Place)) (es.map out) := by
  induction es with
  | nil => exact Gets.nil
  | cons p es ih =>
    exact Gets.cons (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- A value of an outcome typed at an element type is of it, when the type is not one of an instance. -/
theorem ValTy.ofElem {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {E : Elem} {n : Nat}
    (h : ValTy P A Φ v (.elem E) n) (hE : (∀ s, E ≠ .inst s) ∧ ∀ d, E ≠ .row d) : v.OfElem E := by
  cases h with
  | scalar h => exact h
  | inst => exact absurd rfl (hE.1 _)
  | row => exact absurd rfl (hE.2 _)

end Lemma.Ir
