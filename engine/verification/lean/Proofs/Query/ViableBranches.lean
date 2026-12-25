module
public import Proofs.Query.ViableDemand
public import Proofs.Veto

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {Φ : Frame} {k : Key}
  {l : Nat} {D : Definition} {m : MemberDecl}

theorem SourceDemand.not_number {n : ℚ} : ¬ SourceDemand c A ⟨Φ, .number n⟩ k := by
  rintro ⟨Ψ,b,pending,_⟩
  suffices loc : ∀ p, Pending (c.widening A) ⟨Φ,.number n⟩ p → p = ⟨Φ,.number n⟩ by
    cases loc _ pending
  intro p h
  induction h with
  | here => rfl
  | read _ read _ ih =>
    subst_vars
    cases read with
    | step step _ mem =>
      cases step with
      | step s => cases s; cases mem
      | keys eq => simp at eq
    | listOf h | body h => simp [Expr.bodyOp?] at h
    | pick h => simp [Expr.picksFrom?] at h
    | keyElem h | keyPlace h => simp at h

/-- At a concrete site a missing Boolean or number reads no fallback, argument or units.
The name and its declared input are the entire pending path. -/
theorem SourceDemand.concrete_scalar
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (scalar : m.ty = .elem .boolean ∨ m.ty = .elem .number) (free : Φ.instance.argument l = none)
    (concrete : Segment.position 0 ∉ Φ.instance.path) (missing : c.req (Φ.keyOf l) = none)
    (need : SourceDemand c A ⟨Φ, .name l⟩ k) : k = Φ.keyOf l := by
  obtain ⟨Ψ,b,pending,_,matchesKey,_⟩ := need
  suffices loc : ∀ p, Pending (c.widening A) ⟨Φ,.name l⟩ p →
      p = ⟨Φ,.name l⟩ ∨ p = ⟨Φ.instance.frame l,.given l none⟩ by
    rcases loc _ pending with h | h
    · cases h
    cases h
    exact Key.eq_of_matches (Frame.keyOf_no_zero concrete) matchesKey
  have noUnit : ∀ rv f, Shape c Φ.instance.definition l m.ty rv → rv.Names f → False := by
    rcases scalar with h | h <;> rw [h] <;> intro rv f shape names <;> cases shape <;> cases names
  change (c.widening A).ctx.prog.definitions[Φ.instance.definition]? = some D at definition
  intro p h
  induction h with
  | here => exact .inl rfl
  | read _ read _ ih =>
    right
    rcases ih with rfl | rfl
    · cases read with
      | step step _ mem =>
        cases step with
        | step s =>
          cases s with
          | «name» d hm =>
            rw [definition] at d
            cases d
            rw [member] at hm
            cases hm
            simpa [input] using mem
        | keys eq => simp at eq
      | listOf h | body h => simp [Expr.bodyOp?] at h
      | pick h => simp [Expr.picksFrom?] at h
      | keyElem h | keyPlace h => simp at h
    change (c.widening A).ctx.prog.definitions[(Φ.instance.frame l).instance.definition]? = some D at definition
    change (Φ.instance.frame l).instance.argument l = none at free
    change (c.widening A).ctx.req ((Φ.instance.frame l).keyOf l) = none at missing
    cases read with
    | step step _ mem =>
      cases step with
      | step s =>
        cases s with
        | givenBound bound => rw [free] at bound; cases bound
        | givenSupplied _ _ _ supplied => unfold Frame.keyOf at missing; rw [missing] at supplied; cases supplied
        | givenPresent => cases mem
      | supplied => cases mem
      | openReads _ d hm _ shape names =>
        rw [definition] at d
        cases d
        rw [member] at hm
        cases hm
        exact (noUnit _ _ shape names).elim
      | keys eq => simp at eq
    | listOf h | body h => simp [Expr.bodyOp?] at h
    | pick h => simp [Expr.picksFrom?] at h
    | keyElem h | keyPlace h => simp at h
    | supplied _ _ _ supplied => rw [missing] at supplied; cases supplied

/-- A missing required guard is exposed before either arm. A successful
extension establishes its relevance even if it always returns the same
value. -/
theorem SemanticOpen.required_guard {es : List Entry} {e : Entry} {t : Ctx}
    {d body test : Expr} {ty : Ty}
    (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es)
    (place : e.place = ⟨Φ,.choose d [(test,body)] ty⟩)
    (req : RequiredByForm c A ⟨Φ,test⟩ k) (missing : c.req k = none)
    (unique : ∀ j, SourceDemand c A ⟨Φ,test⟩ j → j = k)
    (ext : Extends c t) (success : SuccessfulInput c A e.place t) :
    SemanticOpen c A e.place k := by
  have required : RequiredByForm c A e.place k := by
    rw [place]
    exact .choose (.cond req)
  have no := unavoidable c c A es setup law rfl rfl rfl e entry k required missing
  have pending : e.outcome.HasPresent := by
    obtain ⟨valid,_,_,_,after,total,x,hx,loc,v,value⟩ := success
    exact e.outcome.hasPresent_iff_not_allFinal.mpr fun final =>
      no v ((stabilityTotalExact c t A es after setup valid law total ext e entry x hx
        loc.symm final).symm.trans value)
  obtain ⟨s,source,present⟩ := pending
  refine required.required.needed setup law entry missing source present ?_ ext success
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp entry
  have step := law.1.2 i e get
  rw [place] at step
  generalize e.reads = reads at step
  have guard : ∀ o, Memo.ofEntries (es.take i) ⟨Φ,test⟩ = some o →
      o.NoValue ∧ (o = e.outcome → s.keyOf = some k) := by
    intro o read
    obtain ⟨j,a,_,found,eq,out⟩ := Memo.ofEntries_take read
    have mem := List.mem_of_getElem? found
    refine ⟨out ▸ unavoidable c c A es setup law rfl rfl rfl a mem k
      (eq.symm ▸ req) missing, ?_⟩
    intro same
    rw [← same, ← out] at source
    obtain ⟨key,hkey,demand⟩ := source_coverage c c A es setup setup law
      (QueryTheorems.extends_refl c) a mem s source present
    rw [eq] at demand
    rwa [unique key demand] at hkey
  cases step with
  | choose h =>
    rw [List.reverse_singleton] at h
    cases h with
    | isTrue read _ | isFalse read _ => exact absurd rfl ((guard _ read).1 _)
    | other read _ => exact (guard _ read).2 rfl

end Lemma.Ir
