module
public import Proofs.Veto.ScalarBoundaryCalls
public import Proofs.Query.StableWideIrrelevance

@[expose] public section

namespace Lemma.Ir.ScalarRestriction

open QueryDepthW.Rank

/-- A fixed outcome in the current request. Actual total entries are
usable only if every source is final. References and primitive steps
can also certify an expression whose branch has not been evaluated. -/
inductive Fixed (c : Ctx) : Place → Outcome → Prop where
  | recorded {es : List Entry} {e : Entry} (law : TotalLaw c es)
      (entry : e ∈ es) (final : e.outcome.AllFinal) : Fixed c e.place e.outcome
  | number {Φ q} : Fixed c ⟨Φ,.number q⟩ (.val (.num q))
  | reference {Φ : Frame} {l D m o}
      (definition : c.prog.definitions[Φ.instance.definition]? = some D)
      (member : D.member l = some m)
      (child : Fixed c ⟨Φ.instance.frame l,m.expr⟩ o) : Fixed c ⟨Φ,.name l⟩ o
  | primitive {Φ op o} {args : List (Expr × Value)}
      (children : ∀ a ∈ args, Fixed c ⟨Φ,a.1⟩ (.val a.2))
      (result : primOut c Φ op (args.map Prod.snd) = some o) :
      Fixed c ⟨Φ,.prim op (args.map Prod.fst)⟩ o

variable {c t : Ctx} {A : Annotations} {π : Place} {o v : Outcome} {es : List Entry}

theorem Fixed.later (fixed : Fixed c π o) (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) : Fixed t π o := by
  induction fixed with
  | @recorded es e law entry final =>
    obtain ⟨ts,total⟩ := valid.structural.total
    obtain ⟨f,mem,loc⟩ := HasEntry.extends setup valid law total ext ⟨e,entry,rfl⟩
    have same := stabilityTotalExact c t A es ts setup valid law total ext e entry f mem loc.symm final
    rw [← loc,← same]
    exact .recorded total mem (same.symm ▸ final)
  | number => exact .number
  | reference defn member _ ih => exact .reference (by rw [ext.1]; exact defn) member ih
  | primitive _ result ih =>
    refine .primitive ih ?_
    simpa only [primOut,Ctx.raise,Ctx.subject,Ctx.about,ext.1,ext.2.1] using result

private theorem fixed_args {Φ : Frame} {args : List (Expr × Value)} {os : List Outcome}
    {M : Memo} (gets : Gets M (args.map Prod.fst |>.map fun x => ⟨Φ,x⟩) os)
    (fixed : ∀ a ∈ args, ∀ o, M ⟨Φ,a.1⟩ = some o → o = .val a.2) :
    os.all Outcome.IsVal = true ∧ os.mapM Outcome.value? = some (args.map Prod.snd) := by
  induction args generalizing os with
  | nil => cases gets; exact ⟨rfl,rfl⟩
  | cons a rest ih =>
    cases gets with
    | cons h tail =>
      obtain ⟨values,list⟩ := ih tail (fun b hb => fixed b (List.mem_cons_of_mem _ hb))
      rw [fixed a List.mem_cons_self _ h]
      simp [values,list,Outcome.IsVal,Outcome.value?]

theorem Fixed.read (fixed : Fixed c π o) (setup : Setup c A) (law : TotalLaw c es)
    (lookup : Memo.ofEntries es π = some v) : v = o := by
  induction fixed generalizing v with
  | @recorded ts e total entry final =>
    obtain ⟨_,f,get,loc,out⟩ := RKA.entry_of_memo lookup
    exact out.symm.trans (stabilityTotalExact c c A ts es setup setup total law
      (QueryTheorems.extends_refl c) e entry f (List.mem_of_getElem? get) loc.symm final)
  | number =>
    obtain ⟨_,step⟩ := memo_step law lookup
    exact (step.det (fun _ _ _ a d => Option.some.inj (a.symm.trans d)) .number).2
  | reference defn member _ ih =>
    obtain ⟨_,step⟩ := memo_step law lookup
    cases step with
    | «name» d hm read =>
      rw [defn] at d
      cases d
      rw [member] at hm
      cases hm
      exact ih read
  | primitive _ result ih =>
    obtain ⟨_,step⟩ := memo_step law lookup
    cases step with
    | prim gets applied =>
      obtain ⟨values,list⟩ := fixed_args gets (fun a h _ => ih a h)
      rw [strict,ite_eq_left values,list,Option.bind_some,result] at applied
      exact (Option.some.inj applied).symm

end Lemma.Ir.ScalarRestriction
