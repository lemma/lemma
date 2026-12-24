module
public import Proofs.Sites.U13Vectors
public import Proofs.Plan.ReportsSpots

/-! `graph::unit_vectors` gives the units that `Hnf.nameableUnits` lists and the vectors of
`Hnf.unitVectors` and `Hnf.unitTarget` (`unit_vectors_spec`), and `amount_dimension` is
`Hnf.amountDim` (`amount_dimension_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit
open plan.occurrences.Direct.Insts

open Lemma.Link.Meas Lemma.Link.QueryHnf Lemma.Link.HeapSpec Lemma.Link.TableSpec Lemma.Ir.Hnf

/-! ## `amount_dimension` -/

/-- The dimension of the amounts of an element type of the Rust. -/
def rElemDim : ir.syntax.Elem → Option (alloc.vec.Vec (Usize × I64))
  | .Measure (.Dimension d) => some d
  | .Range (.Measure (.Dimension d)) => some d
  | _ => none

/-- The dimension of the amounts of a type of the Rust. -/
def rTyDim : ir.syntax.Ty → Option (alloc.vec.Vec (Usize × I64))
  | .Elem e => rElemDim e
  | .List e => rElemDim e
  | .Keyed _ _ => none

theorem amount_dimension_eq (ty : ir.syntax.Ty) :
    eval.query.graph.amount_dimension ty = ok (rTyDim ty) := by
  unfold eval.query.graph.amount_dimension
  cases ty with
  | Elem e =>
    cases e with
    | Measure m => cases m <;> rfl
    | Range r =>
      cases r with
      | Number => rfl
      | Measure m => cases m <;> rfl
    | _ => rfl
  | List e =>
    cases e with
    | Measure m => cases m <;> rfl
    | Range r =>
      cases r with
      | Number => rfl
      | Measure m => cases m <;> rfl
    | _ => rfl
  | Keyed _ _ => rfl

/-- What the dimension of the Rust stands for. -/
def DimOptRep : Option (alloc.vec.Vec (Usize × I64)) → Option Dimension → Prop
  | none, none => True
  | some v, some D => DimRep v D
  | _, _ => False

theorem rElemDim_rep {e : ir.syntax.Elem} {f : Elem} (h : ElemRep e f) :
    DimOptRep (rElemDim e) (amountElemDim f) := by
  cases e <;> cases f <;> simp only [ElemRep] at h
  all_goals try exact trivial
  case Measure.measure m n =>
    cases m <;> cases n <;> simp only [MeasRep] at h
    · exact trivial
    · exact h
  case Range.range r s =>
    cases r <;> cases s <;> simp only [RangeOfRep] at h
    · exact trivial
    · rename_i m n
      cases m <;> cases n <;> simp only [MeasRep] at h
      · exact trivial
      · exact h

theorem amount_dimension_rep {ty : ir.syntax.Ty} {T : Ty} (h : TyRep ty T) :
    DimOptRep (rTyDim ty) (amountDim T) := by
  cases ty <;> cases T <;> simp only [TyRep] at h
  · exact rElemDim_rep h
  · exact rElemDim_rep h
  · exact trivial

/-! ## The vectors -/

theorem forall₂_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (hRST : ∀ x y z, R x y → S y z → T x z) :
    ∀ {a : List α} {b : List β} {c : List γ}, List.Forall₂ R a b → List.Forall₂ S b c →
      List.Forall₂ T a c
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => .cons (hRST _ _ _ h1 h2) (forall₂_comp hRST t1 t2)

theorem keysN_tgt : ∀ {T : List (Usize × plan.measures.Wide)} {V : List (Usize × I64)},
    List.Forall₂ TgtOk T V → keysN T = V.map (·.1.val)
  | _, _, .nil => rfl
  | _, _, .cons h t => by
    have ht := keysN_tgt t
    simp only [keysN, List.map_cons] at ht ⊢
    rw [h.1, ht]

theorem wval_tgt {m : Nat} : ∀ {T : List (Usize × plan.measures.Wide)} {V : List (Usize × I64)},
    List.Forall₂ TgtOk T V → (V.map (·.1.val)).Nodup →
      wval T m = ((V.find? fun p => p.1.val == m).map fun p => p.2.val).getD 0
  | _, _, .nil, _ => rfl
  | _, _, .cons (a := w) (b := p) h t, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [Lemma.Link.Meas.wval_cons, List.find?_cons]
    by_cases hpm : p.1.val = m
    · have hw : w.1.val = m := by rw [h.1]; exact hpm
      simp only [hw, ↓reduceIte, hpm, beq_self_eq_true, Option.map_some, Option.getD_some]
      rw [wval_of_not_mem (by rw [keysN_tgt t, ← hpm]; exact hnd.1), h.2.2]
      simp
    · have hw : ¬ w.1.val = m := by rw [h.1]; exact hpm
      have hb : (p.1.val == m) = false := by simpa using hpm
      simp only [hw, ↓reduceIte, hb, zero_add]
      exact wval_tgt t hnd.2

theorem tgt_mem {T : List (Usize × plan.measures.Wide)} {V : List (Usize × I64)}
    (h : List.Forall₂ TgtOk T V) {w : Usize × plan.measures.Wide} (hw : w ∈ T) :
    ∃ p ∈ V, TgtOk w p := by
  induction h with
  | nil => cases hw
  | cons hx _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨_, List.mem_cons_self, hx⟩
    · obtain ⟨p, hp, hwp⟩ := ih hw
      exact ⟨p, List.mem_cons_of_mem _ hp, hwp⟩

theorem dims_keys {P : Program} :
    ∀ {ds : List (alloc.vec.Vec (Usize × plan.measures.Wide))} {out : List (Usize × Usize × Usize)},
      List.Forall₂ (DimOk P) ds out →
      ds.flatMap (fun w => keysN w.val) = (out.map (·.2.1.val)).flatMap fun m => dimAxes (P.dim m)
  | _, _, .nil => rfl
  | _, _, .cons h t => by
    simp only [List.flatMap_cons, List.map_cons]
    rw [dims_keys t, keys_eq_dimAxes h.1.1 (fun p hp => (h.1.2 p hp).2.2.1) h.2]

theorem dimOk_mem {P : Program} {ds : List (alloc.vec.Vec (Usize × plan.measures.Wide))}
    {out : List (Usize × Usize × Usize)} (h : List.Forall₂ (DimOk P) ds out)
    {w : alloc.vec.Vec (Usize × plan.measures.Wide)} (hw : w ∈ ds) : ∃ x ∈ out, DimOk P w x := by
  induction h with
  | nil => cases hw
  | cons hx _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨_, List.mem_cons_self, hx⟩
    · obtain ⟨p, hp, hwp⟩ := ih hw
      exact ⟨p, List.mem_cons_of_mem _ hp, hwp⟩

theorem unitVectors_width (P : Program) (A : Annotations) (d l : Nat) (dim : Dimension) :
    ∀ r ∈ unitVectors P A d l dim, r.length = (unitTarget P A d l dim).length := by
  intro r hr
  unfold unitVectors at hr
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hr
  simp [unitTarget]

/-- What `unit_vectors` needs of the input of a plan. -/
structure VEnv (ctx : eval.context.Ctx) (P : Program) (A : Annotations) : Prop where
  prog : ProgramRep ctx.program P
  rep : P.Fits
  ann : AnnRep ctx.annotations P A
  wfa : WfAnnotations ctx.annotations
  tables : TablesRep ctx.program ctx.annotations ctx.tables
  app : AppAgree ctx P A
  room : ctx.tables.application_of.entries.val.length + memBefore P P.definitions.length + 1 <
    Usize.max

/-- The selected units and the index used to retain first occurrences. -/
def CandidateRun (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (d l : Usize) (units : alloc.vec.Vec (Usize × Usize × Usize)) : Prop :=
  ∃ rank edges flags first seen,
    UEnv ctx P A d.val l.val rank ∧
    flags.val.length = ctx.program.definitions.val.length ∧
    ctx.member_rank d l = ok rank ∧
    eval.query.graph.site_edges ctx = ok edges ∧
    eval.query.graph.site_definitions ctx edges.deref = ok flags ∧
    eval.table.KeyTable.new = ok first ∧
    eval.query.graph.scan_units_loop Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _)
      ctx.program ctx.annotations ctx.tables ctx.request rank flags.deref () ⟨first,alloc.vec.Vec.new _⟩
      0#usize = ok (.Ok units,()) ∧
    UInv (nq P A d.val l.val) (siteRest flags.val ctx.program.definitions.val 0) units.val seen

/-- Selection uses the site and row bounds. Its result has the exact
order of the semantic unit catalogue, independently of any dimension. -/
theorem unit_candidates_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (V : VEnv ctx P A) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m)
    (hroom0 : defRowsFrom ctx.program.definitions.val 0 + 1 ≤ Usize.max) :
    eval.query.graph.unit_candidates ctx d l ⦃ out =>
      out.val.map vals3 = nameableUnits P A d.val l.val ∧
      out.val.length < Usize.max ∧ CandidateRun ctx P A d l out ⦄ := by
  have hlen : ctx.program.definitions.val.length = P.definitions.length := V.prog.1.length_eq
  unfold eval.query.graph.unit_candidates
  obtain ⟨rank, hrk, hrkv⟩ := spec_imp_exists (member_rank_plan V.ann V.wfa V.tables d l hm)
  rw [hrk, bind_ok]
  obtain ⟨edges, he, hel, hok, hall, -, -⟩ := spec_imp_exists
    (site_edges_spec ctx P A V.tables V.prog V.app (by have := V.room; omega))
  rw [he, bind_ok]
  obtain ⟨is_site, hs, hsl, hsite⟩ := spec_imp_exists (site_definitions_spec ctx P A
    (alloc.vec.Vec.deref edges) hlen V.prog.2.2.1 (by rw [Proofs.deref_val]; exact hel)
    (by rw [Proofs.deref_val]; exact hok) (by rw [Proofs.deref_val]; exact hall))
  dsimp only
  rw [hs, bind_ok]
  obtain ⟨seen, hsn, hsne, hsnw⟩ := spec_imp_exists new_spec
  simp only [eval.query.graph.scan_units,Lemma_irEvalTableIndexBuffer.index,hsn,
    bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  have E : UEnv ctx P A d.val l.val rank := ⟨V.prog, V.ann, V.tables, hrkv⟩
  obtain ⟨⟨res,⟨⟩⟩, hl0, out, eq, ⟨seen', hU⟩, hSl⟩ := spec_imp_exists
    (defs_loop_spec E is_site (by rw [hsl, hlen]) (alloc.vec.Vec.new _) seen [] 0#usize
      (by simp) (uinv_init _ seen hsn hsne hsnw) (by simp; omega))
  dsimp only at eq
  subst res
  simp only [hl0,uncurry,bind_ok,spec_ok]
  simp only [List.nil_append] at hU hSl
  -- the units
  have hunits : out.val.map vals3 = nameableUnits P A d.val l.val := by
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [hU.1, h0, siteRest_zero V.prog is_site.val hsite, nameableUnits_eq]
  have hol : out.val.length < Usize.max := by have := hU.2.2.2.1; omega
  exact ⟨hunits, hol, rank, edges, is_site, seen, seen', E, (by rw [hsl, hlen]), hrk, he, hs, hsn, hl0, hU⟩

/-- Intermediate dimensions and dense rows in the order of the candidate units. -/
def VectorRun (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (d l : Usize) (dim : Slice (Usize × I64)) (u : eval.query.graph.UnitVectors) : Prop :=
  eval.query.graph.unit_candidates ctx d l = ok u.units ∧
  CandidateRun ctx P A d l u.units ∧
  ∃ dims target columns,
    eval.query.graph.unit_dimensions_loop Lemma_irEvalQueryGraphUnitBuffer ctx.program
      u.units.deref () (alloc.vec.Vec.new _) 0#usize = ok (.Ok dims,()) ∧
    List.Forall₂ (DimCall ctx.program P) dims.val u.units.val ∧
    eval.query.graph.unit_target_loop Lemma_irEvalQueryGraphUnitBuffer dim ()
      (alloc.vec.Vec.new _) 0#usize = ok (.Ok target,()) ∧
    List.Forall₂ TgtOk target.val dim.val ∧
    eval.query.graph.unit_columns (Lemma_irPlanTypingSlot _) dims.deref target.deref ()
      = ok (.Ok columns,()) ∧
    CInvWithin measureLimit (dims.val.flatMap (fun w => keysN w.val) ++ keysN target.val) columns.val ∧
    eval.query.graph.dense_units_loop Lemma_irEvalQueryGraphUnitBuffer dims.deref columns.deref
      () (alloc.vec.Vec.new _) 0#usize = ok (.Ok u.vectors,()) ∧
    List.Forall₂ (DenseCall columns) u.vectors.val dims.val ∧
    eval.query.graph.dense (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      target.deref columns.deref () = ok (.Ok u.target,()) ∧ u.target.val.length = columns.val.length

/-- **`unit_vectors`**: the units that an amount of the shape of the member may name
(`Hnf.nameableUnits`), and the vectors of their measures and of the dimension of the member at the
measures that occur (`Hnf.unitVectors`, `Hnf.unitTarget`). -/
theorem unit_vectors_run {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (V : VEnv ctx P A) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m)
    (dim : Slice (Usize × I64)) {D : Dimension} (hdim : DimListRep dim.val D) :
    eval.query.graph.unit_vectors ctx d l dim ⦃ u =>
      u.units.val.map vals3 = nameableUnits P A d.val l.val ∧
      QueryHnf.RowsRep u.vectors.val (unitVectors P A d.val l.val D) ∧
      QueryHnf.RowRep u.target.val (unitTarget P A d.val l.val D) ∧
      VectorRun ctx P A d l dim u ⦄ := by
  have space : DimRoom P.measures.length := .of_room V.rep.2.2.1.2.1 (MeasureRoom.of_fits V.rep)
  have hroom0 := defRowsFrom_zero V.prog V.rep
  unfold eval.query.graph.unit_vectors
  obtain ⟨out, select, hunits, hol, selected⟩ :=
    spec_imp_exists (unit_candidates_spec V d l hm hroom0)
  simp only [eval.query.graph.try_unit_vectors,Lemma_irEvalQueryGraphUnitBuffer.candidates,
    select,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨⟨res,⟨⟩⟩, hds, dims, eq, calls⟩ := spec_imp_exists (dims_loop_spec ctx V.prog V.rep.2 space out.deref
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp [alloc.vec.Vec.new]))
  dsimp only at eq
  subst res
  rw [deref_val] at calls
  have hdsv : List.Forall₂ (DimOk P) dims.val out.val := by
    exact calls.imp (fun _ _ h => h.2)
  simp only [eval.query.graph.unit_dimensions,Lemma_irPlanPremisesTableBuffer.fresh,hds,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨⟨res,⟨⟩⟩, htg, target, eq, htgv⟩ := spec_imp_exists (target_loop_spec dim (alloc.vec.Vec.new _)
    0#usize (by simp) (by simp))
  dsimp only at eq
  subst res
  simp only [eval.query.graph.unit_target,Lemma_irPlanPremisesTableBuffer.fresh,htg,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  have hdimnd : (dim.val.map (·.1.val)).Nodup := hdim.1.imp (fun h => Nat.ne_of_lt h)
  have htkeys : keysN target.val = dimAxes D := by
    apply keys_eq_dimAxes
    · rw [keysN_tgt htgv]; exact hdim.1
    · intro w hw
      obtain ⟨p, hp, hwp⟩ := tgt_mem htgv hw
      rw [hwp.2.2]; exact (hdim.2.1 p hp).2
    · intro m
      rw [wval_tgt htgv hdimnd, hdim.2.2 m]
  have hdl : dims.val.length = out.val.length := hdsv.length_eq
  -- the columns
  let bound := min measureLimit Usize.max
  have hdk : ∀ w ∈ dims.val, ∀ p ∈ w.val, p.1.val < bound := by
    intro w hw p hp
    obtain ⟨x, -, hx⟩ := dimOk_mem hdsv hw
    have := (hx.1.2 p hp).1
    have := space.2.2
    have := space.1
    unfold bound
    omega
  have htk : ∀ p ∈ target.val, p.1.val < bound := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := tgt_mem htgv hw
    have hn : w.1.val < measureLimit := by rw [hwp.1]; exact (hdim.2.1 p hp).1
    have hr := hn.trans_le (Nat.min_le_right _ _)
    exact lt_min hn (by omega)
  obtain ⟨⟨res,⟨⟩⟩, hcs, columns, eq, hc⟩ := spec_imp_exists
    (cols_outer_spec (Nat.min_le_right measureLimit Usize.max) dims.deref target.deref
      (by rw [deref_val]; exact hdk) (by rw [deref_val]; exact htk))
  dsimp only at eq
  subst res
  rw [deref_val,deref_val] at hc
  have hcsv : CInvWithin measureLimit (dims.val.flatMap (fun w => keysN w.val) ++ keysN target.val) columns.val :=
    ⟨hc.1, hc.2.1, fun c h => lt_of_lt_of_le (hc.2.2 c h) (Nat.min_le_left _ _)⟩
  simp only [hcs,uncurry,bind_ok]
  have hcols : columns.val.map (·.val) = unitAxes P A d.val l.val D := by
    rw [hcsv.1, dims_keys hdsv, htkeys, unitAxes, unitMeasures, ← hunits, List.map_map]
    rfl
  -- the vectors
  obtain ⟨⟨res,⟨⟩⟩, hvs, vectors, eq, hvsv⟩ := spec_imp_exists (vectors_loop_spec dims.deref columns (by
      rw [deref_val]
      intro w hw
      obtain ⟨x, -, hx⟩ := dimOk_mem hdsv hw
      exact ⟨fun p hp => (hx.1.2 p hp).2.1, hx.1.1.imp (fun h => Nat.ne_of_lt h)⟩)
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp [alloc.vec.Vec.new]))
  dsimp only at eq
  subst res
  rw [deref_val] at hvsv
  simp only [eval.query.graph.dense_units,Lemma_irPlanPremisesTableBuffer.fresh,hvs,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨⟨res,⟨⟩⟩, htv, tv, eq, htvv⟩ := spec_imp_exists (dense_spec (alloc.vec.Vec.deref target)
    (alloc.vec.Vec.deref columns) (by
      rw [Proofs.deref_val]
      intro w hw
      obtain ⟨p, -, hwp⟩ := tgt_mem htgv hw
      exact hwp.2.1)
    (by rw [Proofs.deref_val, htkeys]; exact Finset.sort_nodup _ _))
  dsimp only at eq
  subst res
  simp only [htv,spec_ok,uncurry,bind_ok]
  rw [Proofs.deref_val, Proofs.deref_val] at htvv
  refine ⟨hunits, ?_, ?_, select, selected, dims, target, columns,
    hds, calls, htg, htgv, hcs, hcsv, hvs, hvsv, htv, by rw [QueryHnf.rowRep_length htvv, List.length_map]⟩
  · unfold QueryHnf.RowsRep unitVectors unitMeasures
    rw [← hunits]
    simp only [List.map_map]
    rw [List.forall₂_map_right_iff]
    refine forall₂_comp (fun x w y hxw hwy => ?_) hvsv hdsv
    have : (columns.val.map fun c => wval w.val c.val) =
        (unitAxes P A d.val l.val D).map fun i => P.dim (vals3 y).2.1 i := by
      rw [← hcols, List.map_map]
      apply List.map_congr_left
      intro c _
      exact hwy.2 c.val
    simpa [this] using hxw.2
  · have : (columns.val.map fun c => wval target.val c.val) = unitTarget P A d.val l.val D := by
      unfold unitTarget
      rw [← hcols, List.map_map]
      apply List.map_congr_left
      intro c _
      rw [wval_tgt htgv hdimnd]
      exact (hdim.2.2 c.val).symm
    rw [← this]
    exact htvv

theorem unit_vectors_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (V : VEnv ctx P A) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m)
    (dim : Slice (Usize × I64)) {D : Dimension} (hdim : DimListRep dim.val D) :
    eval.query.graph.unit_vectors ctx d l dim ⦃ u =>
      u.units.val.map vals3 = nameableUnits P A d.val l.val ∧
      QueryHnf.RowsRep u.vectors.val (unitVectors P A d.val l.val D) ∧
      QueryHnf.RowRep u.target.val (unitTarget P A d.val l.val D) ⦄ := by
  exact spec_mono (unit_vectors_run V d l hm dim hdim) fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩

end Lemma.Link.RoomUnit
