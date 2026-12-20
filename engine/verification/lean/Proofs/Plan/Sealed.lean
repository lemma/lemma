module
public import Proofs.Plan.AcyclicMain
public import Proofs.Plan.ScopeOk2
public import Proofs.Plan.Pl2Base

/-! `sealed` and `closed_below` of `engine/src/core/plan/scope.rs`: `sealed` decides `Program.Sealed` of
every definition of the program (`SealedRep`), and `closed_below` with it decides
`Program.ClosedBelow`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The definition `g` has an application that is not closed. -/
def OpenIn (P : Program) (A : Annotations) (g : Nat) : Prop :=
  ∃ a ∈ P.applications A, a.1 = g ∧ ¬ P.Closed a.2.1 a.2.2.1

/-- A definition is sealed exactly when neither it nor a definition of the program that it reaches
in one step or more has an application that is not closed. -/
theorem sealed_iff_open {P : Program} {A : Annotations} (f : Nat) :
    P.Sealed A f ↔ ¬ OpenIn P A f ∧
      ∀ g, g < P.definitions.length → Relation.TransGen (P.Applies A) f g → ¬ OpenIn P A g := by
  have hopen : ∀ g, ¬ OpenIn P A g ↔ ∀ a ∈ P.applications A, a.1 = g → P.Closed a.2.1 a.2.2.1 := by
    intro g
    unfold OpenIn
    constructor
    · intro h a ha hag
      by_contra hc
      exact h ⟨a, ha, hag, hc⟩
    · rintro h ⟨a, ha, hag, hc⟩
      exact hc (h a ha hag)
  constructor
  · intro h
    refine ⟨(hopen f).mpr (h f Relation.ReflTransGen.refl), fun g _ hg => ?_⟩
    exact (hopen g).mpr (h g hg.to_reflTransGen)
  · rintro ⟨h0, h1⟩ g hg
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hg with rfl | hg
    · exact (hopen _).mp h0
    · intro a ha hag
      have hgl : g < P.definitions.length := by
        rw [← hag]; exact ac_app_def_lt ha
      exact (hopen g).mp (h1 g hgl hg) a ha hag

/-- The search over the successors of `acSucc` reaches, among the definitions of the program, what
the applications reach (`Program.Applies`). -/
theorem ac_trans_iff {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (apps : Slice plan.occurrences.Application) (n : Nat)
    (hn : n = P.definitions.length)
    (happs : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A)) (x y : Nat)
    (hy : y < n) :
    Relation.TransGen (fun a b => b ∈ acSucc apps.val n a) x y ↔
      Relation.TransGen (P.Applies A) x y := by
  have hRn : ∀ a b, b ∈ acSucc apps.val n a → P.Applies A a b := by
    intro a b hb
    simp only [acSucc, List.mem_map, List.mem_filter, decide_eq_true_eq] at hb
    obtain ⟨app, ⟨happ, hd, hlt⟩, rfl⟩ := hb
    obtain ⟨x, hx, hrep⟩ := Lemma.Link.QuerySearch.forall₂_mem_left happs happ
    exact ⟨x, hx, by rw [← hrep.1.1]; exact hd, hrep.2.1.1.symm⟩
  have hR : ∀ a b, P.Applies A a b → a < n ∧ (b < n → b ∈ acSucc apps.val n a) := by
    rintro a b ⟨x, hx, rfl, rfl⟩
    refine ⟨by rw [hn]; exact ac_app_def_lt hx, fun hb => ?_⟩
    obtain ⟨app, happ, hrep⟩ := Lemma.Ir.FFold.forall₂_right_mem happs hx
    simp only [acSucc, List.mem_map, List.mem_filter, decide_eq_true_eq]
    refine ⟨app, ⟨happ, hrep.1.1, ?_⟩, hrep.2.1.1⟩
    rw [hrep.2.1.1]; exact hb
  constructor
  · intro h
    exact Relation.TransGen.mono (fun a b h => hRn a b h) _ _ h
  · intro h
    induction h with
    | single hxy => exact Relation.TransGen.single ((hR _ _ hxy).2 hy)
    | @tail b c _ hbc ih =>
      exact Relation.TransGen.tail (ih (hR _ _ hbc).1) ((hR _ _ hbc).2 hy)

/-- `open_app`: the application is not closed. -/
theorem open_app_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    (hP : ProgramRep rp P) (app : plan.occurrences.Application)
    (x : Nat × Nat × List (Nat × Expr) × Bool × Ann) (hx : ApplicationRep rp ra app x) :
    plan.scope.open_app rp app ⦃ r => r = true ↔ ¬ P.Closed x.2.1 x.2.2.1 ⦄ := by
  obtain ⟨-, hap, ⟨nm, hE⟩, -, -⟩ := hx
  obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node hE
  have hlt0 : app.expr.val < rp.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hn0).1
  unfold plan.scope.open_app
  rw [alloc.vec.Vec.index_slice_index, vec_idx app.expr hn0]
  simp only [bind_ok]
  rcases scopeA_apply_dec hE hn0 with ⟨f, nm', args, fl, nl, ars, rfl, he, hd, ha⟩ | ⟨hna, hea⟩
  · simp only [Expr.apply.injEq] at he
    obtain ⟨rfl, -, rfl⟩ := he
    have hlen := hP.1.length_eq
    by_cases hf : f < alloc.vec.Vec.len rp.definitions
    · simp only [hf, ↓reduceIte]
      have hfl : f.val < rp.definitions.val.length := by simpa using hf
      have hcl := scopeA_closed hP f hfl (alloc.vec.Vec.deref args) x.2.2.1
        (by simpa [Lemma.Proofs.deref_val] using ha)
      step with hcl as ⟨b, hb⟩
      rw [← hd.1]
      cases b <;> simp_all
    · simp only [hf, ↓reduceIte, spec_ok]
      have hfl : ¬ f.val < P.definitions.length := by
        have : ¬ f.val < rp.definitions.val.length := by simpa using hf
        omega
      simp only [Bool.false_eq_true, false_iff, not_not]
      rw [← hd.1]
      intro D hD
      exact absurd (List.getElem?_eq_some_iff.mp hD).1 hfl
  · exfalso
    exact hea _ _ _ rfl

/-- `sealed`, loop 0: the marks of the definitions with an application that is not closed start
false. -/
theorem sealed_loop0_spec (n : Usize) (o : alloc.vec.Vec Bool) (d : Usize) (hd : d.val ≤ n.val)
    (hs : o.val = List.replicate d.val false) :
    plan.scope.seal_rows_loop0 o n d ⦃ r => r.val = List.replicate n.val false ⦄ := by
  unfold plan.scope.seal_rows_loop0
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Bool × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val = List.replicate q.2.val false)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold plan.scope.seal_rows_loop0.body
    by_cases hlt : j < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < n.val := by scalar_tac
      have hcap : o.val.length < Usize.max := by
        have := n.hBounds
        have : o.val.length = j.val := by rw [ho]; simp
        scalar_tac
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, ho, hj1, List.replicate_succ']
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = n.val := by scalar_tac
      rw [ho, this]
  · exact ⟨hd, hs⟩

/-- The marks of the definitions among the first `n` that have an application among `L` that is not
closed. -/
def OpenMarks (P : Program) (n : Nat) (L : List (Nat × Nat × List (Nat × Expr) × Bool × Ann))
    (o : List Bool) : Prop :=
  o.length = n ∧ ∀ g, g < n →
    (o[g]? = some true ↔ ∃ y ∈ L, y.1 = g ∧ ¬ P.Closed y.2.1 y.2.2.1)

/-- `sealed`, loop 1: the marks of the definitions with an application that is not closed. -/
theorem sealed_loop1_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hP : ProgramRep rp P)
    (apps : Slice plan.occurrences.Application)
    (happs : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A))
    (o : alloc.vec.Vec Bool) (i : Usize) (hi : i.val ≤ apps.val.length)
    (ho : OpenMarks P P.definitions.length ((P.applications A).take i.val) o.val) :
    plan.scope.seal_rows_loop1 rp.exprs rp.definitions rp.measures rp.root apps o i ⦃ r =>
      OpenMarks P P.definitions.length (P.applications A) r.val ⦄ := by
  have hlA := happs.length_eq
  unfold plan.scope.seal_rows_loop1
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Bool × Usize) =>
      apps.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ apps.val.length ∧
      OpenMarks P P.definitions.length ((P.applications A).take q.2.val) q.1.val)
  · rintro ⟨o, j⟩ ⟨hj, hol, hom⟩
    simp only at hj hol hom ⊢
    unfold plan.scope.seal_rows_loop1.body
    by_cases hlt : j.val < apps.val.length
    · have hlt' : j < Slice.len apps := by simpa [Slice.len, UScalar.lt_equiv] using hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨a, ha⟩ : ∃ a, apps.val[j.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt⟩
      have hix : Slice.index_usize apps j = ok a := by simp [Slice.index_usize, ha]
      rw [hix]
      simp only [bind_ok]
      obtain ⟨y, hy, hrep⟩ := Lemma.Ir.forall₂_getElem? happs ha
      have htake : (P.applications A).take (j.val + 1) = (P.applications A).take j.val ++ [y] := by
        rw [List.take_add_one, hy]; rfl
      have hymem : y ∈ P.applications A := List.mem_of_getElem? hy
      have hyd : y.1 < P.definitions.length := ac_app_def_lt hymem
      have had : a.definition.val = y.1 := hrep.1.1
      have hoa := open_app_spec hP a y hrep
      step with hoa as ⟨b, hb⟩
      cases b with
      | true =>
        simp only [↓reduceIte]
        have hdl : a.definition.val < o.val.length := by omega
        obtain ⟨c, hc⟩ : ∃ c, o.val[a.definition.val]? = some c :=
          ⟨_, List.getElem?_eq_getElem hdl⟩
        rw [vec_idx_mut a.definition hc]
        simp only [bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ⟨by simp [hol], fun g hg => ?_⟩, by omega⟩
        rw [hj1, htake]
        simp only [alloc.vec.Vec.set_val_eq, List.mem_append, List.mem_singleton]
        by_cases hgd : g = a.definition.val
        · subst hgd
          rw [List.getElem?_set_self hdl]
          simp only [true_iff]
          exact ⟨y, Or.inr rfl, had.symm, hb.mp rfl⟩
        · rw [List.getElem?_set_ne (Ne.symm hgd), hom g hg]
          constructor
          · rintro ⟨z, hz, h1, h2⟩; exact ⟨z, Or.inl hz, h1, h2⟩
          · rintro ⟨z, hz | rfl, h1, h2⟩
            · exact ⟨z, hz, h1, h2⟩
            · exact absurd (h1.symm.trans had.symm) hgd
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ⟨hol, fun g hg => ?_⟩, by omega⟩
        rw [hj1, htake, hom g hg]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨z, hz, h1, h2⟩; exact ⟨z, Or.inl hz, h1, h2⟩
        · rintro ⟨z, hz | rfl, h1, h2⟩
          · exact ⟨z, hz, h1, h2⟩
          · exact absurd (hb.mpr h2) (by simp)
    · have hlt' : ¬ j < Slice.len apps := by simpa [Slice.len, UScalar.lt_equiv] using hlt
      simp only [hlt', ↓reduceIte, spec_ok]
      have : j.val = (P.applications A).length := by omega
      rw [this, List.take_length] at hom
      exact ⟨hol, hom⟩
  · exact ⟨hi, ho⟩

/-- `sealed`, loop 3: no definition among the first `n` that the search marked has an application
that is not closed, and `ok1` holds. -/
theorem sealed_loop2_loop0_spec (n : Usize) (o seen : alloc.vec.Vec Bool)
    (ho : o.val.length = n.val) (hs : seen.val.length = n.val) (ok1 : Bool) :
    plan.scope.seal_rows_loop2_loop0 o n seen ok1 0#usize ⦃ r =>
      r = true ↔ ok1 = true ∧
        ∀ k, k < n.val → seen.val[k]? = some true → o.val[k]? = some false ⦄ := by
  unfold plan.scope.seal_rows_loop2_loop0
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ (q.1 = true ↔ ok1 = true ∧
        ∀ k, k < q.2.val → seen.val[k]? = some true → o.val[k]? = some false))
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    unfold plan.scope.seal_rows_loop2_loop0.body
    by_cases hlt : j < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < n.val := by scalar_tac
      obtain ⟨b, hb⟩ : ∃ b, seen.val[j.val]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [alloc.vec.Vec.index_slice_index, vec_idx j hb]
      simp only [bind_ok]
      have hext : ∀ (P0 : Prop), (∀ k, k < j.val + 1 → seen.val[k]? = some true →
          o.val[k]? = some false) ↔ (∀ k, k < j.val → seen.val[k]? = some true →
          o.val[k]? = some false) ∧ (seen.val[j.val]? = some true → o.val[j.val]? = some false) := by
        intro _
        constructor
        · intro h; exact ⟨fun k hk => h k (by omega), h j.val (by omega)⟩
        · rintro ⟨h1, h2⟩ k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
          · exact h1 k hk
          · exact h2
      cases b with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨d, hd⟩ : ∃ d, o.val[j.val]? = some d := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [alloc.vec.Vec.index_slice_index, vec_idx j hd]
        simp only [bind_ok]
        cases d with
        | true =>
          simp only [↓reduceIte, bind_ok]
          step as ⟨j1, hj1⟩
          have hj1' : j1.val = j.val + 1 := hj1
          rw [hj1']
          refine ⟨by omega, ?_, by omega⟩
          rw [hext True]
          simp [hb, hd]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          step as ⟨j1, hj1⟩
          have hj1' : j1.val = j.val + 1 := hj1
          rw [hj1']
          refine ⟨by omega, ?_, by omega⟩
          rw [hext True, hc]
          simp [hd]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨j1, hj1⟩
        have hj1' : j1.val = j.val + 1 := hj1
        rw [hj1']
        refine ⟨by omega, ?_, by omega⟩
        rw [hext True, hc]
        simp [hb]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = n.val := by scalar_tac
      rw [hc, this]
  · exact ⟨by simp, by simp⟩

/-- `sealed`, loop 2: the decision of `Program.Sealed` of every definition up to `f`. -/
theorem sealed_loop2_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (apps : Slice plan.occurrences.Application)
    (happs : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A))
    (n : Usize) (hn : n.val = P.definitions.length) (o : alloc.vec.Vec Bool)
    (ho : OpenMarks P P.definitions.length (P.applications A) o.val)
    (successors : alloc.vec.Vec (alloc.vec.Vec Usize))
    (hS : AcSuccRep P.definitions.length (acSucc apps.val P.definitions.length) successors)
    (hSn : ∀ d, d < P.definitions.length → ∀ y ∈ acSucc apps.val P.definitions.length d,
      y < P.definitions.length)
    (out marks : alloc.vec.Vec Bool) (queue : alloc.vec.Vec Usize) (cycle : Bool)
    (f : Usize) (hf : f.val ≤ n.val) (hl : out.val.length = f.val)
    (hout : ∀ k b, out.val[k]? = some b → (b = true ↔ P.Sealed A k))
    (hcycle : cycle = true ↔ ∀ k, k < f.val →
      ¬ Relation.TransGen (fun a b => b ∈ acSucc apps.val P.definitions.length a) k k) :
    plan.scope.seal_rows_loop2 successors o out marks queue n cycle f ⦃ r =>
      SealedRep r.1.val P A ∧ (r.2 = true ↔ P.Acyclic A) ⦄ := by
  obtain ⟨hol, hom⟩ := ho
  obtain ⟨hsl, hsucc⟩ := hS
  unfold plan.scope.seal_rows_loop2
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec Usize × Bool × Usize) =>
      n.val - q.2.2.2.2.val)
    (inv := fun (out, _, _, cycle, j) => j.val ≤ n.val ∧ out.val.length = j.val ∧
      (∀ k b, out.val[k]? = some b → (b = true ↔ P.Sealed A k)) ∧
      (cycle = true ↔ ∀ k, k < j.val →
        ¬ Relation.TransGen (fun a b => b ∈ acSucc apps.val P.definitions.length a) k k))
  · rintro ⟨out, marks, queue, cycle, j⟩ ⟨hj, hl, hout, hcy⟩
    simp only at hj hl hout hcy ⊢
    unfold plan.scope.seal_rows_loop2.body
    by_cases hlt : j < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < n.val := by scalar_tac
      have hjN : j.val < P.definitions.length := by omega
      have hsl' : (alloc.vec.Vec.deref successors).val.length = P.definitions.length := by
        rw [Lemma.Proofs.deref_val]; exact hsl
      have hsucc' : ∀ d, d < P.definitions.length →
          ∃ w, (alloc.vec.Vec.deref successors).val[d]? = some w ∧
            w.val.map (·.val) = acSucc apps.val P.definitions.length d := by
        intro d hd; rw [Lemma.Proofs.deref_val]; exact hsucc d hd
      have hr := ac_reached (alloc.vec.Vec.deref successors) hsl' hsucc' hSn j hjN marks queue
      step with hr as ⟨seen, stack, hseenl, _, hseen⟩
      obtain ⟨back, hbck⟩ : ∃ b, seen.val[j.val]? = some b :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [vec_idx j hbck,bind_ok]
      have next : (if back then false else cycle) = true ↔ ∀ k, k < j.val + 1 →
          ¬ Relation.TransGen (fun a b => b ∈ acSucc apps.val P.definitions.length a) k k := by
        have atStart := hseen j.val hjN
        rw [hbck,Option.some.injEq] at atStart
        rw [Nat.forall_lt_succ_right, ← hcy, ← atStart]
        cases back <;> simp
      rw [show (if back then ok false else ok cycle) = ok (if back then false else cycle) by
        split <;> rfl,bind_ok]
      obtain ⟨b, hb⟩ : ∃ b, o.val[j.val]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [vec_idx j hb]
      simp only [bind_ok]
      have hinner := sealed_loop2_loop0_spec n o seen (by omega) (by omega) (¬ b)
      step with hinner as ⟨c, hc⟩
      have hcap : out.val.length < Usize.max := by have := n.hBounds; scalar_tac
      step as ⟨out1, hout1⟩
      step as ⟨j1, hj1⟩
      have hcS : c = true ↔ P.Sealed A j.val := by
        rw [hc, sealed_iff_open]
        have hopen : ∀ g, g < P.definitions.length →
            (o.val[g]? = some false ↔ ¬ OpenIn P A g) := by
          intro g hg
          obtain ⟨e, he⟩ : ∃ e, o.val[g]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have := hom g hg
          rw [he] at this ⊢
          unfold OpenIn
          cases e <;> simp_all
        constructor
        · rintro ⟨h0, h1⟩
          refine ⟨?_, fun g hg hfg => ?_⟩
          · rw [← hopen j.val hjN, hb]
            cases b <;> simp_all
          · rw [← hopen g hg]
            exact h1 g (by omega) ((hseen g hg).mpr
              ((ac_trans_iff apps P.definitions.length rfl happs j.val g hg).mpr hfg))
        · rintro ⟨h0, h1⟩
          refine ⟨?_, fun k hk hsk => ?_⟩
          · have := (hopen j.val hjN).mpr h0
            rw [hb] at this
            simp at this; simp [this]
          · have hk' : k < P.definitions.length := by omega
            exact (hopen k hk').mpr (h1 k hk'
              ((ac_trans_iff apps P.definitions.length rfl happs j.val k hk').mp
                ((hseen k hk').mp hsk)))
      refine ⟨by omega, by simp [hout1, hl, hj1], ?_, by simpa [hj1] using next, by omega⟩
      intro k e hk
      rw [hout1] at hk
      rcases Nat.lt_or_ge k out.val.length with hkl | hkl
      · rw [List.getElem?_append_left hkl] at hk
        exact hout k e hk
      · rw [List.getElem?_append_right hkl] at hk
        have hk0 : k - out.val.length = 0 := by
          by_contra hne
          have : (k - out.val.length) ≥ 1 := by omega
          simp [List.getElem?_eq_none (by simp; omega : [c].length ≤ k - out.val.length)] at hk
        rw [hk0] at hk
        simp at hk
        subst hk
        have : k = j.val := by omega
        rw [this]; exact hcS
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = n.val := by scalar_tac
      rw [this, hn] at hcy
      exact ⟨⟨by omega, hout⟩, hcy.trans (ac_iff apps _ rfl happs)⟩
  · exact ⟨hf, hl, hout, hcycle⟩

/-- `sealed` decides `Program.Sealed` of every definition of the program. -/
theorem sealed_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hP : ProgramRep rp P) (apps : Slice plan.occurrences.Application)
    (happs : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A)) :
    plan.scope.sealed (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer _)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer _)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer _) directEdges rp apps () ⦃ r =>
        ∃ out, r = (.Ok out,()) ∧ SealedRep out.1.val P A ∧ (out.2 = true ↔ P.Acyclic A) ⦄ := by
  have hlen : rp.definitions.val.length = P.definitions.length := hP.1.length_eq
  have hdef : ∀ a ∈ apps.val, a.definition.val < rp.definitions.val.length := by
    intro a ha
    obtain ⟨x, hx, hrep⟩ := Lemma.Link.QuerySearch.forall₂_mem_left happs ha
    rw [hlen, hrep.1.1]
    exact ac_app_def_lt hx
  have hnl : (alloc.vec.Vec.len rp.definitions).val = P.definitions.length := by
    simpa using hlen
  obtain ⟨r,run,succ,rfl,hsucc⟩ := Lemma.Proofs.spec_imp_exists (ac_successors rp apps hdef)
  simp only [plan.scope.sealed,run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,bind_ok,uncurry]
  unfold plan.scope.seal_rows
  have h0 := sealed_loop0_spec (alloc.vec.Vec.len rp.definitions) (alloc.vec.Vec.new Bool) 0#usize
    (by simp) (by simp [alloc.vec.Vec.new])
  step with h0 as ⟨o0, ho0⟩
  have h1 := sealed_loop1_spec hP apps happs o0 0#usize (by simp) ⟨by simp [ho0, hnl],
    fun g hg => by simp [ho0, List.getElem?_replicate]⟩
  step with h1 as ⟨o1, ho1⟩
  rw [hlen] at hsucc
  have hSn : ∀ d, d < P.definitions.length → ∀ y ∈ acSucc apps.val P.definitions.length d,
      y < P.definitions.length := by
    intro d _ y hy
    simp only [acSucc, List.mem_map, List.mem_filter, decide_eq_true_eq] at hy
    obtain ⟨app, ⟨-, -, hlt⟩, rfl⟩ := hy
    exact hlt
  have h2 := sealed_loop2_spec apps happs (alloc.vec.Vec.len rp.definitions) hnl o1 ho1 succ
    hsucc hSn (alloc.vec.Vec.new Bool) (alloc.vec.Vec.new Bool) (alloc.vec.Vec.new Usize) true
    0#usize (by simp) (by simp [alloc.vec.Vec.new])
    (fun k b hk => by simp [alloc.vec.Vec.new] at hk) (by simp)
  step with h2 as ⟨out,hout,hcycle⟩
  exact ⟨out,rfl,hout,hcycle⟩

/-- A definition that is not in the program applies nothing, so it is sealed. -/
theorem sealed_of_ge {P : Program} {A : Annotations} {d : Nat} (hd : P.definitions.length ≤ d) :
    P.Sealed A d := by
  rw [sealed_iff_open]
  have hno : ∀ x ∈ P.applications A, x.1 ≠ d := fun x hx h => by
    have := ac_app_def_lt hx; omega
  refine ⟨fun ⟨a, ha, had, _⟩ => hno a ha had, fun g _ hg => ?_⟩
  obtain ⟨y, ⟨a, ha, had, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hg
  exact absurd had (hno a ha)

end Lemma.Link
