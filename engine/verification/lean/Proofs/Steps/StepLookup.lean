module
public import Proofs.Steps.KeyedLookup
public import Proofs.Steps.StepLookupBase
public import Proofs.Steps.StepLookupDistinct
public import Proofs.Steps.StepRaise
public import Proofs.Steps.PureOutcomes

/-! The rule of `lookup` (`step_lookup` of `engine/src/core/eval/steps_lists.rs`): `StepRefines.lookup`. The
table that it looks in is an outcome of an answer, which `index` made (`AnswerKeyedDistinct`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- The keys of a `lookup` of the program are fewer than `nameLimit` (`Program.Counted`). -/
theorem lookup_arity {c : Ctx} (hr : c.Representable) {t : Expr} {ks : List Expr}
    (hH : c.prog.HasExpr (.lookup t ks)) : ks.length < nameLimit := by
  have h := hr.1.2.2.1.2.2.2.2.2.2.1 _ hH
  have h1 := h.1
  simp only [Expr.parts, List.length_cons] at h1
  omega

section dispatch
variable {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
  {place : eval.outcome.Place} {cursor : Usize}

theorem step_eq_lookup {t : Usize} {ks : alloc.vec.Vec Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Lookup t ks)) :
    eval.steps.step ctx heap memo place cursor =
      eval.steps_lists.step_lookup ctx heap memo place t (alloc.vec.Vec.deref ks) := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_unique {l : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Unique l)) :
    eval.steps.step ctx heap memo place cursor =
      eval.steps_lists.step_keyed ctx heap memo place l false cursor := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

theorem step_eq_index {l : Usize}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Index l)) :
    eval.steps.step ctx heap memo place cursor =
      eval.steps_lists.step_keyed ctx heap memo place l true cursor := by
  unfold eval.steps.step
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]
  unfold eval.steps_lists.step_list_operator
  rw [vec_index_ok _ _ _ hn]
  simp only [Std.bind_ok]

end dispatch

theorem lookup_loop_spec (ks : Slice Usize) (exprs : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ ks.val.length) (hb : exprs.val.length + (ks.val.length - i.val) ≤ Usize.max) :
    eval.steps_lists.step_lookup_loop ks exprs i ⦃ r => r.val = exprs.val ++ ks.val.drop i.val ⦄ := by
  unfold eval.steps_lists.step_lookup_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => ks.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ks.val.length ∧
      q.1.val.length + (ks.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ ks.val.drop q.2.val = exprs.val ++ ks.val.drop i.val)
  · rintro ⟨c, j⟩ ⟨hj, hcb, hc⟩
    simp only at hj hcb hc ⊢
    unfold eval.steps_lists.step_lookup_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < ks.val.length := by simpa [Slice.len_val] using hlt
      step as ⟨x, hx⟩
      have hcl : c.val.length < Usize.max := by omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      have hl' : c'.val.length = c.val.length + 1 := by simp [hc']
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hc', hj', ← hc, List.drop_eq_getElem_cons hlt', hx]
      simp
    · have hlt' : ¬ j.val < ks.val.length := by simpa [Slice.len_val] using hlt
      simp only [spec_ok]
      rw [← hc, List.drop_of_length_le (by omega)]
      simp
  · exact ⟨hi, hb, rfl⟩

theorem lookup_exprs_spec (t : Usize) (ks : Slice Usize) (hk : ks.val.length < Usize.max) :
    (do
      let exprs ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) t
      eval.steps_lists.step_lookup_loop ks exprs 0#usize) ⦃ r => r.val = t :: ks.val ⦄ := by
  step as ⟨e0, he0⟩
  step with lookup_loop_spec ks e0 0#usize (by simp) (by simp [he0, alloc.vec.Vec.new]; omega) as ⟨e1, he1⟩
  simpa [he0, alloc.vec.Vec.new] using he1

/-- The places that `lookup` reads. -/
def lookupPlaces (Φ : Frame) (xt : Expr) (xks : List Expr) : List Place :=
  (xt :: xks).map fun e => ⟨Φ, e⟩

theorem lookup_distinct {es : List Entry}
    {Φ : Frame} {xt : Expr} {rest : List Place} {os' : List Outcome}
    {Q : List (Instance × List Value) → Prop}
    (hD : ∀ rows, Memo.ofEntries es ⟨Φ, xt⟩ = some (.val (.keyed rows)) → Q rows)
    (hgets : Gets (Memo.ofEntries es) (⟨Φ, xt⟩ :: rest) os') {xs : List Value}
    (hxs : os'.mapM Outcome.value? = some xs) :
    ∀ rows vs', xs = .keyed rows :: vs' → Q rows := by
  intro rows vs' hx
  cases hgets with
  | cons hm hr =>
    rename_i o os''
    cases o with
    | violation ss hs => simp [List.mapM_cons, Outcome.value?] at hxs
    | val v =>
      simp only [List.mapM_cons, Outcome.value?, Option.bind_eq_bind, Option.bind_some] at hxs
      cases h2 : os''.mapM Outcome.value? with
      | none => simp [h2] at hxs
      | some ys =>
        simp only [h2, Option.bind_some, Option.pure_def, Option.some.injEq] at hxs
        subst hxs
        simp only [List.cons.injEq] at hx
        obtain ⟨rfl, -⟩ := hx
        exact hD rows hm

theorem lk_mapM_value_length : ∀ {os : List Outcome} {xs : List Value},
    os.mapM Outcome.value? = some xs → xs.length = os.length
  | [], xs, h => by simp at h; subst h; rfl
  | o :: os, xs, h => by
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?] at h
      cases hh : os.mapM Outcome.value? with
      | none => simp [hh] at h
      | some ys =>
        simp [hh] at h
        subst h
        simp [lk_mapM_value_length hh]
    | violation S hS => simp [List.mapM_cons, Outcome.value?] at h

/-- The values that `lookup` reads: the table and one for each key, at most `2 ^ 51`. -/
theorem lk_values_length {M : Memo} {Φ : Frame} {xt : Expr} {xks : List Expr}
    {os : List Outcome} {xs : List Value} (hxk : xks.length < nameLimit)
    (hg : Gets M (lookupPlaces Φ xt xks) os) (hxs : os.mapM Outcome.value? = some xs) :
    xs.length ≤ 2 ^ 51 := by
  rw [lk_mapM_value_length hxs, s1_gets_length hg]
  simp only [lookupPlaces, List.length_map, List.length_cons]
  unfold nameLimit at hxk
  omega

theorem step_lookup_char (hG : Helper.gather)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {L : Limits} {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (t : Usize) (ks : Slice Usize) (Φ : Frame) (xt : Expr)
    (xks : List Expr) (hkl : ks.val.length < Usize.max) (hxk : xks.length < nameLimit)
    (hD : ∀ rows, Memo.ofEntries es ⟨Φ, xt⟩ = some (.val (.keyed rows)) → Distinct rows)
    (hRL : ∀ rows, Memo.ofEntries es ⟨Φ, xt⟩ = some (.val (.keyed rows)) →
      ∀ r ∈ rows, Lemma.Link.KeyRangeLast r.2)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (ht : ExprRep ctx.program.exprs.nodes.val t.val xt)
    (hks : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val) (ks.val.map (·.val)) xks)
    (hdef : ∀ os', Gets (Memo.ofEntries es) (lookupPlaces Φ xt xks) os' →
      strict os' (lookupOut c Φ) ≠ none) :
    eval.steps_lists.step_lookup ctx heap memo place t ks ⦃ r =>
      ExtWf' ctx.program.exprs.nodes.val heap r.2 ∧ CellsSmall r.2 ∧
      match r.1 with
      | .Need q _ => (∃ πq, PlaceRep ctx.program.exprs.nodes.val r.2 q πq) ∧
          r.2.cells.val.length ≤ heap.cells.val.length ∧
          ∀ πq, PlaceRep ctx.program.exprs.nodes.val r.2 q πq →
            ∃ pre post, lookupPlaces Φ xt xks = pre ++ πq :: post ∧
              Memo.ofEntries es πq = none ∧ ∀ r ∈ pre, Memo.ofEntries es r ≠ none
      | .Done rs o => ∃ os' o', Gets (Memo.ofEntries es) (lookupPlaces Φ xt xks) os' ∧
          strict os' (lookupOut c Φ) = some o' ∧
          DoneRep ctx.program.exprs.nodes.val r.2 rs o (lookupPlaces Φ xt xks) o' ∧
          r.2.cells.val.length ≤ heap.cells.val.length + 3 ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hsm : CellsSmall heap := hE.2.2.2.2.2.2.2.2
  unfold eval.steps_lists.step_lookup
  rw [← Std.bind_assoc]
  refine spec_bind (lookup_exprs_spec t ks hkl) ?_
  intro exprs hexprs
  have hx : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val)
      ((alloc.vec.Vec.deref exprs).val.map (·.val)) (xt :: xks) := by
    rw [deref_val, hexprs]; exact .cons ht hks
  have hpr := places_of_rep place.frame Φ (alloc.vec.Vec.deref exprs) (xt :: xks) hΦ hx
  step with hpr as ⟨reads, hreads⟩
  have hreads' : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
      (alloc.vec.Vec.deref reads).val (lookupPlaces Φ xt xks) := by
    rw [deref_val]; exact hreads
  obtain ⟨hgot, hcomp, hneed, ⟨g, hgr⟩, hgn⟩ :=
    hG ctx heap c L memo es (alloc.vec.Vec.deref reads) _ hE.core hreads'
  have hg0 : ExtWf' ctx.program.exprs.nodes.val heap heap := (Grew.refl hwf).toExt'
  rw [hgr]
  cases g with
  | Need q =>
    simp only [Std.bind_ok]
    refine (spec_ok _).mpr ⟨hg0, hsm, hgn q hgr, le_refl _, ?_⟩
    intro πq hπq
    exact hneed q hgr πq hπq
  | Got os =>
    simp only [Std.bind_ok]
    obtain ⟨os', hos, hgets⟩ := hgot os hgr
    have hP := pureEnv_self' hE
    obtain ⟨sr, heapS, hsr, hgS, hspec⟩ := s1_spec_exists_pair
      (s1_strict hwf (s1_pure_room hP) (alloc.vec.Vec.deref os) (by rw [deref_val]; exact hos))
    rw [hsr]
    simp only [Std.bind_ok, uncurry]
    cases sr with
    | Values vs =>
      have hS : heap = heapS := (s1_strict_values_heap hsr).symm
      subst hS
      obtain ⟨xs, hxs, hvs⟩ := hspec
      have hval : strict os' (lookupOut c Φ) = lookupOut c Φ xs := strict_values' hxs _
      have hvr : ValuesRep ctx.program.exprs.nodes.val heap (alloc.vec.Vec.deref vs) xs := by
        rw [ValuesRep, deref_val]; exact hvs
      have hD := lookup_distinct hD (rest := (xks.map fun e => ⟨Φ, e⟩)) hgets hxs
      have hRL := lookup_distinct hRL (rest := (xks.map fun e => ⟨Φ, e⟩)) hgets hxs
      have hΦ' : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ := hΦ
      have hsp := kd_lookup_out_spec ctx heap c place.frame Φ (alloc.vec.Vec.deref vs) xs hP hΦ' hvr
        (lk_values_length hxk hgets hxs) hD hRL
      obtain ⟨⟨r, heap'⟩, hr, hg, hrep⟩ := spec_imp_exists hsp
      dsimp only
      rw [hr]
      simp only [Std.bind_ok]
      have hdf := hdef os' hgets
      rw [hval] at hdf
      cases r with
      | none =>
        cases hap : lookupOut c Φ xs with
        | none => exact absurd hap hdf
        | some _ => rw [hap] at hrep; exact hrep.elim
      | some o =>
        cases hap : lookupOut c Φ xs with
        | none => rw [hap] at hrep; exact hrep.elim
        | some o'' =>
          rw [hap] at hrep
          refine (spec_ok _).mpr ⟨hg.toExt', hg.2.2.2 hsm, os', o'', hgets, by rw [hval, hap], ?_, hg.2.2.1⟩
          exact ⟨placesMono hg.1 hreads, hrep⟩
    | Violation o =>
      obtain ⟨hnall, hor⟩ := hspec
      have hval : strict os' (lookupOut c Φ) = Outcome.combined os' := strict_needed' hnall _
      dsimp only
      refine (spec_ok _).mpr ⟨hgS.toExt', hgS.2.2.2 hsm, ?_⟩
      cases hnd : Outcome.combined os' with
      | none => rw [hnd] at hor; exact hor.elim
      | some o'' =>
        rw [hnd] at hor
        exact ⟨os', o'', hgets, by rw [hval, hnd], ⟨placesMono hgS.1 hreads, hor⟩,
          by show heapS.cells.val.length ≤ heap.cells.val.length + 3; have := hgS.2.2.1; omega⟩

theorem step_lookup_fail (hG : Helper.gather)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {L : Limits} {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (t : Usize) (ks : Slice Usize) (Φ : Frame) (xt : Expr)
    (xks : List Expr) (hkl : ks.val.length < Usize.max) (hxk : xks.length < nameLimit)
    (hD : ∀ rows, Memo.ofEntries es ⟨Φ, xt⟩ = some (.val (.keyed rows)) → Distinct rows)
    (hRL : ∀ rows, Memo.ofEntries es ⟨Φ, xt⟩ = some (.val (.keyed rows)) →
      ∀ r ∈ rows, Lemma.Link.KeyRangeLast r.2)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (ht : ExprRep ctx.program.exprs.nodes.val t.val xt)
    (hks : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val) (ks.val.map (·.val)) xks)
    (os' : List Outcome) (hgets : Gets (Memo.ofEntries es) (lookupPlaces Φ xt xks) os')
    (hnone : strict os' (lookupOut c Φ) = none) :
    ∃ e, eval.steps_lists.step_lookup ctx heap memo place t ks = .fail e := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  unfold eval.steps_lists.step_lookup
  obtain ⟨exprs, hexr, hexprs⟩ := spec_imp_exists (lookup_exprs_spec t ks hkl)
  rw [← Std.bind_assoc, hexr]
  simp only [Std.bind_ok]
  have hx : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val)
      ((alloc.vec.Vec.deref exprs).val.map (·.val)) (xt :: xks) := by
    rw [deref_val, hexprs]; exact .cons ht hks
  have hpr := places_of_rep place.frame Φ (alloc.vec.Vec.deref exprs) (xt :: xks) hΦ hx
  obtain ⟨reads, hreadsr, hreads⟩ := spec_imp_exists hpr
  rw [hreadsr]
  simp only [Std.bind_ok]
  have hreads' : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
      (alloc.vec.Vec.deref reads).val (lookupPlaces Φ xt xks) := by
    rw [deref_val]; exact hreads
  obtain ⟨hgot, hcomp, hneed, ⟨g, hgr⟩, hgn⟩ :=
    hG ctx heap c L memo es (alloc.vec.Vec.deref reads) _ hE.core hreads'
  obtain ⟨os, hgr, hos⟩ := hcomp os' hgets
  rw [hgr]
  simp only [Std.bind_ok]
  have hP := pureEnv_self' hE
  obtain ⟨sr, heapS, hsr, hgS, hspec⟩ := s1_spec_exists_pair
    (s1_strict hwf (s1_pure_room hP) (alloc.vec.Vec.deref os) (by rw [deref_val]; exact hos))
  rw [hsr]
  simp only [Std.bind_ok, uncurry]
  cases sr with
  | Values vs =>
    have hS : heap = heapS := (s1_strict_values_heap hsr).symm
    subst hS
    obtain ⟨xs, hxs, hvs⟩ := hspec
    have hval : strict os' (lookupOut c Φ) = lookupOut c Φ xs := strict_values' hxs _
    have hvr : ValuesRep ctx.program.exprs.nodes.val heap (alloc.vec.Vec.deref vs) xs := by
      rw [ValuesRep, deref_val]; exact hvs
    have hD := lookup_distinct hD (rest := (xks.map fun e => ⟨Φ, e⟩)) hgets hxs
    have hRL := lookup_distinct hRL (rest := (xks.map fun e => ⟨Φ, e⟩)) hgets hxs
    have hsp := kd_lookup_out_spec ctx heap c place.frame Φ (alloc.vec.Vec.deref vs) xs hP hΦ hvr
      (lk_values_length hxk hgets hxs) hD hRL
    obtain ⟨⟨r, heap'⟩, hr, hg, hrep⟩ := spec_imp_exists hsp
    dsimp only
    rw [hr]
    simp only [Std.bind_ok]
    cases r with
    | none => exact ⟨.panic, rfl⟩
    | some o =>
      cases hap : lookupOut c Φ xs with
      | none => rw [hap] at hrep; exact hrep.elim
      | some o'' => rw [hval, hap] at hnone; cases hnone
  | Violation o =>
    obtain ⟨hnall, hor⟩ := hspec
    have hval : strict os' (lookupOut c Φ) = Outcome.combined os' := strict_needed' hnall _
    rw [hval] at hnone
    rw [hnone] at hor
    exact hor.elim

/-- The keys of a `lookup` of the program fit a `usize` (`Program.Counted`, 64-bit platform). -/
theorem lookup_keys_small {c : Ctx} (hr : c.Representable) {xt : Expr} {xks : List Expr}
    (hH : c.prog.HasExpr (.lookup xt xks)) {nodes : List ir.program.Node}
    {ks : alloc.vec.Vec Usize}
    (hks : List.Forall₂ (ExprRep nodes) (ks.val.map (·.val)) xks) : ks.val.length < Usize.max := by
  have h1 := lookup_arity hr hH
  have h2 : ks.val.length = xks.length := by simpa using hks.length_eq
  have h3 : System.Platform.numBits = 64 := hr.1.1
  have hb : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp [Usize.max, UScalarTy.numBits, Usize.numBits]
  have hn : nameLimit = 2 ^ 32 := rfl
  rw [hb, h3]
  rw [hn] at h1
  omega

/-- `StepRefines.lookup`: the expression of a place of the family `lookup` is an expression of the
program (the premise of `StepAt`: `c.prog.HasExpr π.expr`). -/
theorem stepAt_lookup : StepRefines.lookup := by
  have hG := helper_gather
  apply stepAt_of_bodyE
  intro ctx heap c L memo es place π hE hpl hfam hHas' hEx
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  obtain ⟨Φ, e⟩ := π
  have hΦ := hpl.1
  have hop := hpl.2
  simp only at hΦ hop
  cases e <;> simp only [Fam.lookup] at hfam
  rename_i xt xks
  have hHas : c.prog.HasExpr (.lookup xt xks) := by
    rcases hHas' with h | ⟨m, u, h⟩
    · exact h
    · exact absurd h (by simp)
  cases hop
  rename_i t ks hn ht hks
  have hD : ∀ rows, Memo.ofEntries es ⟨Φ, xt⟩ = some (.val (.keyed rows)) → Distinct rows := by
    intro rows hm
    exact hEx.lookupDistinct xt xks rfl _ (by simp) rows hm
  have hRL : ∀ rows, Memo.ofEntries es ⟨Φ, xt⟩ = some (.val (.keyed rows)) →
      ∀ r ∈ rows, Lemma.Link.KeyRangeLast r.2 := by
    intro rows hm
    exact hEx.lookupRangeLast xt xks rfl rows hm
  rw [step_eq_lookup hn]
  have hkl' : (alloc.vec.Vec.deref ks).val.length < Usize.max := by
    rw [deref_val]
    exact lookup_keys_small hE.2.2.1 hHas hks
  have hks' : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val)
      ((alloc.vec.Vec.deref ks).val.map (·.val)) xks := by
    rw [deref_val]; simpa [ids] using hks
  by_cases hdef : ∀ os', Gets (Memo.ofEntries es) (lookupPlaces Φ xt xks) os' →
      strict os' (lookupOut c Φ) ≠ none
  · have hch := step_lookup_char hG hE place t (alloc.vec.Vec.deref ks) Φ xt xks hkl' (lookup_arity hE.2.2.1 hHas) hD hRL hΦ ht hks' hdef
    apply stepBody_of_char'
    · intro s heap' hok
      obtain ⟨⟨s0, h0⟩, hr0, hg, hcs, hpost⟩ := spec_imp_exists hch
      have hrr : (s0, h0) = (s, heap') := by rw [hr0] at hok; simpa using hok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrr
      refine ⟨hg.1, hg.2, hcs, ?_⟩
      cases s0 with
      | Done rs o =>
        obtain ⟨os', o', hgets, hstr, hd, hgl⟩ := hpost
        have hgl' : h0.cells.val.length ≤ heap.cells.val.length + 3 := hgl
        exact ⟨_, _, hd, Step.lookup hgets hstr, by
          omega⟩
      | Need q k =>
        obtain ⟨hex, hl0, hn'⟩ := hpost
        refine ⟨hex, Nat.le_add_right_of_le hl0, fun πq hπq M' rs' o' hext hstep => ?_⟩
        cases hstep
        exact hn' πq hπq
    · rintro ⟨rs, o, hstep⟩
      cases hstep with
      | lookup hgets hstr =>
        obtain ⟨⟨s0, h0⟩, hr0, hg, hcs, hpost⟩ := spec_imp_exists hch
        cases s0 with
        | Done rs1 o1 => exact ⟨rs1, o1, h0, hr0⟩
        | Need q k =>
          obtain ⟨hex, hl0, hn'⟩ := hpost
          obtain ⟨πq, hπq⟩ := hex
          obtain ⟨pre, post, h1, h2, h3⟩ := hn' πq hπq
          exfalso
          have : πq ∈ lookupPlaces Φ xt xks := by rw [h1]; simp
          exact gets_defd' hgets πq this h2
    · rintro ⟨M', rs', o', hext, hstep⟩
      obtain ⟨⟨s0, h0⟩, hr0, hg, hcs, hpost⟩ := spec_imp_exists hch
      exact ⟨s0, h0, hr0⟩
  · have hdef' : ∃ os', Gets (Memo.ofEntries es) (lookupPlaces Φ xt xks) os' ∧
        strict os' (lookupOut c Φ) = none := by
      by_contra hcon
      exact hdef (fun os' hg hs => hcon ⟨os', hg, by simpa using hs⟩)
    obtain ⟨os', hgets, hnone⟩ := hdef'
    obtain ⟨e', hfail⟩ := step_lookup_fail hG hE place t (alloc.vec.Vec.deref ks) Φ xt xks hkl' (lookup_arity hE.2.2.1 hHas) hD hRL
      hΦ ht hks' os' hgets hnone
    apply stepBody_of_char'
    · intro s heap' hok
      rw [hfail] at hok; simp at hok
    · rintro ⟨rs, o, hstep⟩
      cases hstep with
      | lookup hgets' hstr =>
        have := gets_det_ext' (Memo.agree_self _) hgets hgets'
        subst this
        rw [hnone] at hstr; cases hstr
    · rintro ⟨M', rs', o', hext, hstep⟩
      exfalso
      cases hstep with
      | lookup hgets' hstr =>
        have h1 := gets_of_ext' hext hgets' (gets_defd' hgets)
        have h2 := gets_det_ext' (Memo.agree_self _) hgets h1
        subst h2
        rw [hnone] at hstr; cases hstr



end Lemma.Link.Lists
