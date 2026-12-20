module
public import Proofs.Plan.PremisesPass

/-! `plan.premises.Facts.new`: the labels of the applications, the matrix of flags that holds
without the rule `row`, and the fixed point of the passes. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link
open plan.premises plan.occurrences

abbrev directTables {T : Type} := Direct.Insts.Lemma_irPlanPremisesTableBuffer T

theorem PremLabelsOfArguments_spec (args : Slice ir.program.Argument) :
    plan.occurrences.labels_of_arguments args (alloc.vec.Vec.new Usize) ⦃ r => r.val = args.val.map (·.label) ⦄ := by
  unfold plan.occurrences.labels_of_arguments plan.occurrences.labels_of_arguments_loop
    plan.occurrences.labels_of_arguments_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => args.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ args.val.length ∧ q.1.val = (args.val.take q.2.val).map (·.label))
  · rintro ⟨out, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    split_ifs with hl
    · have hs : i.val < args.val.length := hl
      step as ⟨a, ha⟩
      have hlen : out.val.length < Usize.max := by
        rw [h]; simp
        have := args.property
        omega
      step as ⟨out1, ho1⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ho1, h, hi', List.take_succ_eq_append_getElem hs, ha, List.map_append]
      simp only [List.map_cons, List.map_nil]
    · simp only [spec_ok]
      have : i.val = args.val.length := by scalar_tac
      rw [h, this]; simp
  · simp

theorem PremArgumentLabels_spec (program : ir.program.Program) (a : plan.occurrences.Application)
    (f n : Usize) (args : alloc.vec.Vec ir.program.Argument)
    (h : program.exprs.nodes.val[a.expr.val]? = some (.Apply f n args)) :
    plan.occurrences.argument_labels program a ⦃ r => r.val = args.val.map (·.label) ⦄ := by
  obtain ⟨hb, hn⟩ := PremIndex_of_getElem? h
  unfold plan.occurrences.argument_labels plan.occurrences.arguments_of
  step as ⟨nd, hnd⟩
  have : nd = .Apply f n args := by rw [hnd]; exact hn
  subst this
  simp only [bind_ok]
  refine spec_mono (PremLabelsOfArguments_spec _) ?_
  intro r hr
  simpa [alloc.vec.Vec.deref] using hr

/-- The expression of an application is an application node. -/
def PremAppsOk (program : ir.program.Program) (apps : List plan.occurrences.Application) : Prop :=
  ∀ (k : Nat) (a : plan.occurrences.Application), apps[k]? = some a → ∃ (f n : Usize) (args : alloc.vec.Vec ir.program.Argument),
    program.exprs.nodes.val[a.expr.val]? = some (ir.program.Node.Apply f n args)

/-- The labels that the application `k` binds. -/
def PremLabelsAt (program : ir.program.Program) (apps : List plan.occurrences.Application)
    (labels : List (alloc.vec.Vec Usize)) (k : Nat) : Prop :=
  ∀ a : plan.occurrences.Application, apps[k]? = some a → ∃ (f n : Usize) (args : alloc.vec.Vec ir.program.Argument),
    program.exprs.nodes.val[a.expr.val]? = some (ir.program.Node.Apply f n args) ∧
    ∃ ls, labels[k]? = some ls ∧ ls.val = args.val.map (·.label)

theorem PremNewLoop0_spec (program : ir.program.Program) (apps : alloc.vec.Vec plan.occurrences.Application)
    (hA : PremAppsOk program apps.val) :
    label_table directTables directTables program (alloc.vec.Vec.deref apps) () ⦃ r =>
      ∃ labels, r = (.Ok labels,()) ∧ labels.val.length = apps.val.length ∧
        ∀ k, PremLabelsAt program apps.val labels.val k ⦄ := by
  simp only [label_table,directTables,Direct.Insts.Lemma_irPlanPremisesTableBuffer,Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
    bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  unfold label_rows label_rows_loop label_rows_loop.body
  unfold PremAppsOk at hA
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Usize) × Direct × Usize) => apps.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ apps.val.length ∧ q.1.val.length = q.2.2.val ∧
      ∀ k, k < q.2.2.val → PremLabelsAt program apps.val q.1.val k)
  · rintro ⟨labels,_,a⟩ ⟨ha, hlen, h⟩
    simp only at ha hlen h ⊢
    split_ifs with hl
    · have hs : a.val < apps.val.length := by simpa using (show a.val < (alloc.vec.Vec.deref apps).val.length from hl)
      have get : (alloc.vec.Vec.deref apps).val[a.val]? = some apps.val[a.val] := by
        rw [deref_val,List.getElem?_eq_getElem hs]
      simp only [slice_at a get,bind_ok]
      let a1 := apps.val[a.val]
      have ha1 : a1 = apps.val[a.val] := rfl
      obtain ⟨f, n, args, hn⟩ := hA a.val a1 (by rw [ha1, List.getElem?_eq_getElem hs])
      simp only [arguments_of,ha1.symm,vec_at a1.expr hn,
        bind_ok,Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      step with PremLabelsOfArguments_spec (alloc.vec.Vec.deref args) as ⟨v,hv⟩
      rw [deref_val] at hv
      have hlt : labels.val.length < Usize.max := by
        have := apps.property; omega
      step as ⟨labels1, hl1⟩
      step as ⟨a2, ha2⟩
      refine ⟨by scalar_tac, by rw [hl1]; simp [hlen, ha2], ?_, by scalar_tac⟩
      intro k hk a' hk'
      rcases Nat.lt_succ_iff_lt_or_eq.mp (ha2 ▸ hk) with hlt' | heq
      · obtain ⟨f', n', args', hn', ls, hls, hls2⟩ := h k hlt' a' hk'
        exact ⟨f', n', args', hn', ls, by rw [hl1, List.getElem?_append_left (by omega)]; exact hls, hls2⟩
      · subst heq
        have : a' = a1 := by
          rw [ha1] at *
          rw [List.getElem?_eq_getElem hs] at hk'
          exact (Option.some.inj hk').symm
        subst this
        exact ⟨f, n, args, hn, v, by rw [hl1, ← hlen]; simp, by rw [hv]⟩
    · simp only [spec_ok]
      have : a.val = apps.val.length := by
        have endAt : ¬ a.val < apps.val.length := by simpa using (show ¬ a.val < (alloc.vec.Vec.deref apps).val.length from hl)
        omega
      exact ⟨labels,rfl,by omega, fun k a' hk' => by
        have hk'' : k < apps.val.length := (PremIndex_of_getElem? hk').1
        exact h k (by omega) a' hk'⟩
  · simp

/-- The definition `d` is the root, or an application of it does not bind the label. -/
def PremDirect (rp : ir.program.Program) (apps : List plan.occurrences.Application)
    (labels : List (alloc.vec.Vec Usize)) (d label : Usize) : Prop :=
  d = rp.root ∨ ∃ k, PremDirectAt apps labels d label k

/-- `PremDirect` of a definition given by its number. -/
def PremDirectN (rp : ir.program.Program) (apps : List plan.occurrences.Application)
    (labels : List (alloc.vec.Vec Usize)) (d : Nat) (label : Usize) : Prop :=
  d = rp.root.val ∨ ∃ (k : Nat) (a : plan.occurrences.Application) (ls : alloc.vec.Vec Usize),
      apps[k]? = some a ∧ labels[k]? = some ls ∧ a.applied.val = d ∧
    ¬ ∃ j, j < ls.val.length ∧ ls.val[j]? = some label

theorem PremDirect_iff (rp : ir.program.Program) (apps : List plan.occurrences.Application)
    (labels : List (alloc.vec.Vec Usize)) (d label : Usize) :
    PremDirect rp apps labels d label ↔ PremDirectN rp apps labels d.val label := by
  unfold PremDirect PremDirectN PremDirectAt
  constructor
  · rintro (h | ⟨k, a, ls, h1, h2, h3, h4⟩)
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨k, a, ls, h1, h2, by rw [h3], h4⟩
  · rintro (h | ⟨k, a, ls, h1, h2, h3, h4⟩)
    · exact Or.inl (UScalar.eq_of_val_eq h)
    · exact Or.inr ⟨k, a, ls, h1, h2, UScalar.eq_of_val_eq h3, h4⟩

/-- The member `i` of the definition `d` is open without the rule `row`. -/
def PremDirectMem (rp : ir.program.Program) (apps : List plan.occurrences.Application)
    (labels : List (alloc.vec.Vec Usize)) (d i : Nat) : Prop :=
  ∃ (rd : ir.program.Definition) (rm : ir.program.Member),
    rp.definitions.val[d]? = some rd ∧ rd.members.val[i]? = some rm ∧
    PremDirectN rp apps labels d rm.label

theorem PremNewLoop1Inner_spec (rp : ir.program.Program) (hw : PremWf rp)
    (apps : alloc.vec.Vec plan.occurrences.Application) (labels : alloc.vec.Vec (alloc.vec.Vec Usize))
    (hl : labels.val.length = apps.val.length) (d : Usize) (rd : ir.program.Definition)
    (hrd : rp.definitions.val[d.val]? = some rd) :
    open_rows_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root (alloc.vec.Vec.deref apps) (alloc.vec.Vec.deref labels) d
      (alloc.vec.Vec.new Bool) 0#usize ⦃ r =>
      r.val.length = rd.members.val.length ∧ ∀ j rm, rd.members.val[j]? = some rm →
        ∃ b, r.val[j]? = some b ∧ (b = true ↔ PremGv rp d.val j ∧ PremDirectN rp apps.val labels.val d.val rm.label) ⦄ := by
  unfold open_rows_loop0_loop0 open_rows_loop0_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × Usize) => rd.members.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rd.members.val.length ∧ q.1.val.length = q.2.val ∧
      ∀ j rm, j < q.2.val → rd.members.val[j]? = some rm →
        ∃ b, q.1.val[j]? = some b ∧
          (b = true ↔ PremGv rp d.val j ∧ PremDirectN rp apps.val labels.val d.val rm.label))
  · rintro ⟨flags, m⟩ ⟨hm, hlen, h⟩
    simp only at hm hlen h ⊢
    have hdb : d.val < rp.definitions.length := by
      simpa [alloc.vec.Vec.length] using (PremIndex_of_getElem? hrd).1
    step as ⟨d1, hd1⟩
    have e1 : d1 = rd := by rw [hd1]; exact (PremIndex_of_getElem? hrd).2
    subst e1
    by_cases hlt : m < d1.members.len
    · have hms : m.val < d1.members.val.length := hlt
      obtain ⟨rm, hrm⟩ : ∃ rm, d1.members.val[m.val]? = some rm :=
        ⟨_, List.getElem?_eq_getElem hms⟩
      simp only [hlt, ↓reduceIte]
      step as ⟨m1, hm1⟩
      have e2 : m1 = rm := by rw [hm1]; exact (PremIndex_of_getElem? hrm).2
      subst e2
      step with PremIsGivenMember_spec rp hw d m d1 m1 hrd hrm as ⟨b, hb⟩
      have hlenf : flags.val.length < Usize.max := by
        have := d1.members.property; omega
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        step with PremOpenDirectly_spec rp (alloc.vec.Vec.deref apps) (alloc.vec.Vec.deref labels) d
          m1.label (by simpa [alloc.vec.Vec.deref] using hl) as ⟨b1, hb1⟩
        step as ⟨flags1, hf1⟩
        step as ⟨m2, hm2⟩
        refine ⟨by scalar_tac, by rw [hf1]; simp [hlen, hm2], ?_, by scalar_tac⟩
        intro j rm' hj hj'
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hm2 ▸ hj) with hlt' | heq
        · obtain ⟨b', hb', hb''⟩ := h j rm' hlt' hj'
          exact ⟨b', by rw [hf1, List.getElem?_append_left (by omega)]; exact hb', hb''⟩
        · subst heq
          rw [hrm] at hj'
          have := Option.some.inj hj'
          subst this
          refine ⟨b1, by rw [hf1, ← hlen]; simp, ?_⟩
          have hdir : (d = rp.root ∨ ∃ k, PremDirectAt apps.val labels.val d m1.label k) ↔
              PremDirectN rp apps.val labels.val d.val m1.label :=
            PremDirect_iff rp apps.val labels.val d m1.label
          rw [hb1]
          constructor
          · intro hd'
            obtain ⟨u, f, hh⟩ := hb.mp hbt
            exact ⟨⟨d1, m1, u, f, hrd, hrm, hh⟩, hdir.mp (by simpa [alloc.vec.Vec.deref] using hd')⟩
          · rintro ⟨_, hd'⟩
            simpa [alloc.vec.Vec.deref] using hdir.mpr hd'
      · have hbf : b = false := Bool.eq_false_iff.mpr hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        step as ⟨flags1, hf1⟩
        step as ⟨m2, hm2⟩
        refine ⟨by scalar_tac, by rw [hf1]; simp [hlen, hm2], ?_, by scalar_tac⟩
        intro j rm' hj hj'
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hm2 ▸ hj) with hlt' | heq
        · obtain ⟨b', hb', hb''⟩ := h j rm' hlt' hj'
          exact ⟨b', by rw [hf1, List.getElem?_append_left (by omega)]; exact hb', hb''⟩
        · subst heq
          rw [hrm] at hj'
          have := Option.some.inj hj'
          subst this
          refine ⟨false, by rw [hf1, ← hlen]; simp, ?_⟩
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro hg
          exact absurd (hb.mpr (by
            obtain ⟨rd', rm', u, f, h1, h2, h3⟩ := hg
            rw [hrd] at h1; have := Option.some.inj h1; subst this
            rw [hrm] at h2; have := Option.some.inj h2; subst this
            exact ⟨u, f, h3⟩)) hbt
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : m.val = d1.members.val.length := by
        have : ¬ m.val < d1.members.val.length := hlt
        omega
      refine ⟨by omega, fun j rm hj => ?_⟩
      exact h j rm (by have := (PremIndex_of_getElem? hj).1; omega) hj
  · exact ⟨by simp, by simp, fun j rm hj => by simp at hj⟩

/-- The matrix of the members that are open without the rule `row`. -/
def PremBase (rp : ir.program.Program) (apps : List plan.occurrences.Application)
    (labels : List (alloc.vec.Vec Usize)) (o : List (alloc.vec.Vec Bool)) : Prop :=
  PremShape rp o ∧ ∀ d i, PremOn o d i ↔ PremGv rp d i ∧ PremDirectMem rp apps labels d i

theorem PremNewLoop1_spec (rp : ir.program.Program) (hw : PremWf rp)
    (apps : alloc.vec.Vec plan.occurrences.Application) (labels : alloc.vec.Vec (alloc.vec.Vec Usize))
    (hl : labels.val.length = apps.val.length) :
    open_table directTables directTables rp (alloc.vec.Vec.deref apps) (alloc.vec.Vec.deref labels) () ⦃ r =>
      ∃ op, r = (.Ok op,()) ∧ PremBase rp apps.val labels.val op.val ⦄ := by
  simp only [open_table,directTables,Direct.Insts.Lemma_irPlanPremisesTableBuffer,Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
    bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  unfold open_rows open_rows_loop0 open_rows_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Bool) × Direct × Usize) =>
      rp.definitions.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ rp.definitions.val.length ∧ q.1.val.length = q.2.2.val ∧
      ∀ d rd, d < q.2.2.val → rp.definitions.val[d]? = some rd →
        ∃ v : alloc.vec.Vec Bool, q.1.val[d]? = some v ∧ v.val.length = rd.members.val.length ∧
          ∀ j rm, rd.members.val[j]? = some rm → ∃ b, v.val[j]? = some b ∧
            (b = true ↔ PremGv rp d j ∧ PremDirectN rp apps.val labels.val d rm.label))
  · rintro ⟨op,_,d⟩ ⟨hd, hlen, h⟩
    simp only at hd hlen h ⊢
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · have hds : d.val < rp.definitions.val.length := hlt
      obtain ⟨rd, hrd⟩ : ∃ rd, rp.definitions.val[d.val]? = some rd :=
        ⟨_, List.getElem?_eq_getElem hds⟩
      simp only [hlt,↓reduceIte,vec_at d hrd,
        bind_ok,Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      step with PremNewLoop1Inner_spec rp hw apps labels hl d rd hrd as ⟨flags, hf1, hf2⟩
      have hlo : op.val.length < Usize.max := by have := rp.definitions.property; omega
      step as ⟨open1, ho1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by scalar_tac, by rw [ho1]; simp [hlen, hd1], ?_, by scalar_tac⟩
      intro d' rd' hd' hrd'
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hd1 ▸ hd') with hlt' | heq
      · obtain ⟨v, hv, hv2, hv3⟩ := h d' rd' hlt' hrd'
        exact ⟨v, by rw [ho1, List.getElem?_append_left (by omega)]; exact hv, hv2, hv3⟩
      · subst heq
        rw [hrd] at hrd'
        have := Option.some.inj hrd'
        subst this
        exact ⟨flags, by rw [ho1, ← hlen]; simp, hf1, hf2⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : d.val = rp.definitions.val.length := by
        have : ¬ d.val < rp.definitions.val.length := hlt
        omega
      refine ⟨op,rfl,⟨by omega, fun d' rd hrd => ?_⟩, fun d' i => ?_⟩
      · have := (PremIndex_of_getElem? hrd).1
        obtain ⟨v, hv, hv2, _⟩ := h d' rd (by omega) hrd
        exact ⟨v, hv, hv2⟩
      · constructor
        · rintro ⟨v, hv, hvi⟩
          have hd' : d' < op.val.length := (PremIndex_of_getElem? hv).1
          obtain ⟨rd, hrd⟩ : ∃ rd, rp.definitions.val[d']? = some rd :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨v', hv', hv2, hv3⟩ := h d' rd (by omega) hrd
          rw [hv] at hv'
          have := Option.some.inj hv'
          subst this
          have hi := (PremIndex_of_getElem? hvi).1
          obtain ⟨rm, hrm⟩ : ∃ rm, rd.members.val[i]? = some rm :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨b, hb, hb2⟩ := hv3 i rm hrm
          rw [hvi] at hb
          have := Option.some.inj hb
          subst this
          obtain ⟨hg, hdir⟩ := hb2.mp rfl
          exact ⟨hg, rd, rm, hrd, hrm, hdir⟩
        · rintro ⟨hg, rd, rm, hrd, hrm, hdir⟩
          have := (PremIndex_of_getElem? hrd).1
          obtain ⟨v, hv, hv2, hv3⟩ := h d' rd (by omega) hrd
          obtain ⟨b, hb, hb2⟩ := hv3 i rm hrm
          exact ⟨v, hv, by rw [hb]; exact congrArg some (hb2.mpr ⟨hg, hdir⟩)⟩
  · exact ⟨by simp, by simp, fun d rd hd => by simp at hd⟩

end Lemma.Link
