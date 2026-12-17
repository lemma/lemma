module
public import Proofs.Room.U13Vectors
public import Proofs.Room.SpanLoop
public import Proofs.Plan.ReportsSpots
public import Proofs.Room.U2HnfRoom

/-! `graph::unit_vectors` gives the units that `Hnf.nameableUnits` lists and the vectors of
`Hnf.unitVectors` and `Hnf.unitTarget` (`unit_vectors_spec`), `amount_dimension` is
`Hnf.amountDim` (`amount_dimension_spec`), `room::unit_span_fails` decides `SpanFails`
(`unit_span_fails_spec`), and so `Decide.unitSpan` holds (`unitSpan_proof`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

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
    rw [wval_cons, List.find?_cons]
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
structure VectorEnv (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (R : Program → Prop) : Prop where
  prog : ProgramRep ctx.program P
  rep : R P
  ann : AnnRep ctx.annotations P A
  wfa : WfAnnotations ctx.annotations
  tables : TablesRep ctx.program ctx.annotations ctx.tables
  app : AppAgree ctx P A
  room : ctx.tables.application_of.entries.val.length + memBefore P P.definitions.length + 1 <
    Usize.max

abbrev VEnv (ctx : eval.context.Ctx) (P : Program) (A : Annotations) :=
  VectorEnv ctx P A Program.Representable

/-- The selected units and the index used to retain first occurrences. -/
def CandidateRun (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (d l : Usize) (units : alloc.vec.Vec (Usize × Usize × Usize)) : Prop :=
  ∃ rank edges flags first seen,
    ctx.member_rank d l = ok rank ∧
    eval.query.graph.site_edges ctx = ok edges ∧
    eval.query.graph.site_definitions ctx edges.deref = ok flags ∧
    eval.table.KeyTable.new = ok first ∧
    eval.query.graph.unit_candidates_loop0 ctx.program ctx.annotations ctx.tables ctx.request
      (alloc.vec.Vec.new _) rank flags first 0#usize = ok units ∧
    UInv (nq P A d.val l.val) (siteRest flags.val ctx.program.definitions.val 0) units.val seen

/-- Selection uses the site and row bounds. Its result has the exact
order of the semantic unit catalogue, independently of any dimension. -/
theorem unit_candidates_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    {R : Program → Prop} (V : VectorEnv ctx P A R) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m)
    (hroom0 : defRowsFrom ctx.program.definitions.val 0 + 1 ≤ Usize.max) :
    eval.query.graph.unit_candidates ctx d l ⦃ out =>
      out.val.map vals3 = nameableUnits P A d.val l.val ∧
      out.val.length < Usize.max ∧ CandidateRun ctx P A d l out ⦄ := by
  have hlen : ctx.program.definitions.val.length = P.definitions.length := V.prog.1.length_eq
  unfold eval.query.graph.unit_candidates
  obtain ⟨rank, hrk, hrkv⟩ := spec_imp_exists (member_rank_plan V.ann V.wfa V.tables d l hm)
  rw [hrk, bind_ok]
  obtain ⟨edges, he, hel, hok, hall, -, hcnt⟩ := spec_imp_exists
    (site_edges_spec ctx P A V.tables V.prog V.app (by have := V.room; omega))
  rw [he, bind_ok]
  obtain ⟨is_site, hs, hsl, hsite⟩ := spec_imp_exists (site_definitions_spec ctx P A
    (alloc.vec.Vec.deref edges) hlen V.prog.2.2.1.1 (by rw [Proofs.deref_val]; exact hel)
    (by rw [Proofs.deref_val]; exact hok) (by rw [Proofs.deref_val]; exact hall)
    (by rw [Proofs.deref_val]; have := V.room; omega))
  dsimp only
  rw [hs, bind_ok]
  obtain ⟨seen, hsn, hsne, hsnw⟩ := spec_imp_exists new_spec
  rw [hsn, bind_ok]
  have E : UEnv ctx P A d.val l.val rank := ⟨V.prog, V.ann, V.tables, hrkv⟩
  obtain ⟨out, hl0, ⟨seen', hU⟩, hSl⟩ := spec_imp_exists
    (defs_loop_spec E is_site (by rw [hsl, hlen]) (alloc.vec.Vec.new _) seen [] 0#usize
      (by simp) (uinv_init _ seen hsn hsne hsnw) (by simp; omega))
  rw [hl0, spec_ok]
  simp only [List.nil_append] at hU hSl
  -- the units
  have hunits : out.val.map vals3 = nameableUnits P A d.val l.val := by
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [hU.1, h0, siteRest_zero V.prog is_site.val hsite, nameableUnits_eq]
  have hol : out.val.length < Usize.max := by have := hU.2.2.2.1; omega
  exact ⟨hunits, hol, rank, edges, is_site, seen, seen', hrk, he, hs, hsn, hl0, hU⟩

/-- Intermediate dimensions and dense rows in the order of the candidate units. -/
def VectorRun (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (d l : Usize) (dim : Slice (Usize × I64)) (u : eval.query.graph.UnitVectors) : Prop :=
  eval.query.graph.unit_candidates ctx d l = ok u.units ∧
  CandidateRun ctx P A d l u.units ∧
  ∃ dims target columns,
    eval.query.graph.unit_vectors_loop0 ctx.program u.units (alloc.vec.Vec.with_capacity _ u.units.len) 0#usize = ok dims ∧
    List.Forall₂ (DimCall ctx.program P) dims.val u.units.val ∧
    eval.query.graph.unit_vectors_loop1 dim (alloc.vec.Vec.new _) 0#usize = ok target ∧
    List.Forall₂ TgtOk target.val dim.val ∧
    eval.query.graph.unit_vectors_loop2 dims target (alloc.vec.Vec.new _) 0#usize = ok columns ∧
    CInv (dims.val.flatMap (fun w => keysN w.val) ++ keysN target.val) columns.val ∧
    eval.query.graph.unit_vectors_loop3 dims columns (alloc.vec.Vec.with_capacity _ dims.len) 0#usize = ok u.vectors ∧
    List.Forall₂ (DenseCall columns) u.vectors.val dims.val ∧
    eval.query.graph.dense target.deref columns.deref = ok u.target

/-- **`unit_vectors`**: the units that an amount of the shape of the member may name
(`Hnf.nameableUnits`), and the vectors of their measures and of the dimension of the member at the
measures that occur (`Hnf.unitVectors`, `Hnf.unitTarget`). -/
theorem unit_vectors_for {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (V : VectorEnv ctx P A Walkable) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m)
    (dim : Slice (Usize × I64)) {D : Dimension} (hdim : DimListRep dim.val D)
    (hroom0 : defRowsFrom ctx.program.definitions.val 0 + 1 ≤ Usize.max)
    (axes : ¬ Platform64 → ∀ x ∈ dimAxes D, x < Usize.max) :
    eval.query.graph.unit_vectors ctx d l dim ⦃ u =>
      u.units.val.map vals3 = nameableUnits P A d.val l.val ∧
      QueryHnf.RowsRep u.vectors.val (unitVectors P A d.val l.val D) ∧
      QueryHnf.RowRep u.target.val (unitTarget P A d.val l.val D) ∧
      VectorRun ctx P A d l dim u ⦄ := by
  have space : DimRoom P.measures.length := by
    rcases V.rep.1 with h | h
    · exact .of_wide h V.rep.2.2.1.2.1
    · exact .of_small h.measures
  unfold eval.query.graph.unit_vectors
  obtain ⟨out, select, hunits, hol, selected⟩ :=
    spec_imp_exists (unit_candidates_spec V d l hm hroom0)
  simp only [select, bind_ok]
  -- the dimensions of the units
  obtain ⟨dims, hds, calls⟩ := spec_imp_exists (dims_loop_spec ctx V.prog V.rep.2 space out
    (alloc.vec.Vec.with_capacity _ out.len) 0#usize (by simp) (by simp [alloc.vec.Vec.with_capacity]))
  have hdsv : List.Forall₂ (DimOk P) dims.val out.val := by
    exact calls.imp (fun _ _ h => h.2)
  rw [hds, bind_ok]
  -- the dimension of the member
  obtain ⟨target, htg, htgv⟩ := spec_imp_exists (target_loop_spec dim (alloc.vec.Vec.new _)
    0#usize (by simp) (by simp))
  rw [htg, bind_ok]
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
  let bound := min nameLimit Usize.max
  have hdk : ∀ w ∈ dims.val, ∀ p ∈ w.val, p.1.val < bound := by
    intro w hw p hp
    obtain ⟨x, -, hx⟩ := dimOk_mem hdsv hw
    have := (hx.1.2 p hp).1
    have := V.rep.2.2.1.2.1
    have := space.1
    unfold bound
    omega
  have htk : ∀ p ∈ target.val, p.1.val < bound := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := tgt_mem htgv hw
    have hn : w.1.val < nameLimit := by rw [hwp.1]; exact (hdim.2.1 p hp).1
    apply lt_min hn
    by_cases h : Platform64
    · have := room_usize_max h
      unfold nameLimit at hn
      omega
    · apply axes h
      rw [← htkeys]
      exact List.mem_map_of_mem hw
  obtain ⟨columns, hcs, hc⟩ := spec_imp_exists (cols_outer_spec (Nat.min_le_right nameLimit Usize.max) dims target hdk htk
    (by omega) (alloc.vec.Vec.new _) 0#usize (by simp)
    (by simp [colKeys, CInvWithin]))
  have hcsv : CInv (dims.val.flatMap (fun w => keysN w.val) ++ keysN target.val) columns.val :=
    ⟨hc.1, hc.2.1, fun c h => lt_of_lt_of_le (hc.2.2 c h) (Nat.min_le_left _ _)⟩
  simp only [hcs, bind_ok]
  have hcols : columns.val.map (·.val) = unitAxes P A d.val l.val D := by
    rw [hcsv.1, dims_keys hdsv, htkeys, unitAxes, unitMeasures, ← hunits, List.map_map]
    rfl
  -- the vectors
  obtain ⟨vectors, hvs, hvsv⟩ := spec_imp_exists (vectors_loop_spec dims columns (by
      intro w hw
      obtain ⟨x, -, hx⟩ := dimOk_mem hdsv hw
      exact ⟨fun p hp => (hx.1.2 p hp).2.1, hx.1.1.imp (fun h => Nat.ne_of_lt h)⟩)
    (alloc.vec.Vec.with_capacity _ dims.len) 0#usize (by simp) (by simp [alloc.vec.Vec.with_capacity]))
  rw [hvs, bind_ok]
  -- the target
  obtain ⟨tv, htv, htvv⟩ := spec_imp_exists (dense_spec (alloc.vec.Vec.deref target)
    (alloc.vec.Vec.deref columns) (by
      rw [Proofs.deref_val]
      intro w hw
      obtain ⟨p, -, hwp⟩ := tgt_mem htgv hw
      exact hwp.2.1)
    (by rw [Proofs.deref_val, htkeys]; exact Finset.sort_nodup _ _))
  rw [htv, bind_ok, spec_ok]
  rw [Proofs.deref_val, Proofs.deref_val] at htvv
  refine ⟨hunits, ?_, ?_, select, selected, dims, target, columns,
    hds, calls, htg, htgv, hcs, hcsv, hvs, hvsv, htv⟩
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

theorem unit_vectors_run {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (V : VEnv ctx P A) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m)
    (dim : Slice (Usize × I64)) {D : Dimension} (hdim : DimListRep dim.val D) :
    eval.query.graph.unit_vectors ctx d l dim ⦃ u =>
      u.units.val.map vals3 = nameableUnits P A d.val l.val ∧
      QueryHnf.RowsRep u.vectors.val (unitVectors P A d.val l.val D) ∧
      QueryHnf.RowRep u.target.val (unitTarget P A d.val l.val D) ∧
      VectorRun ctx P A d l dim u ⦄ := by
  exact unit_vectors_for ⟨V.prog, ⟨Or.inl V.rep.1, V.rep.2⟩, V.ann, V.wfa, V.tables, V.app,
    V.room⟩ d l hm dim hdim (defRowsFrom_zero V.prog V.rep) (fun h => (h V.rep.1).elim)

theorem unit_vectors_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (V : VEnv ctx P A) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m)
    (dim : Slice (Usize × I64)) {D : Dimension} (hdim : DimListRep dim.val D) :
    eval.query.graph.unit_vectors ctx d l dim ⦃ u =>
      u.units.val.map vals3 = nameableUnits P A d.val l.val ∧
      QueryHnf.RowsRep u.vectors.val (unitVectors P A d.val l.val D) ∧
      QueryHnf.RowRep u.target.val (unitTarget P A d.val l.val D) ⦄ := by
  exact spec_mono (unit_vectors_run V d l hm dim hdim) fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩

/-! ## `unit_span_fails` and `Decide.unitSpan` -/

/-- The members of the definitions together are fewer than the nodes of the trees of the
annotations at the spots: every member has a tree of at least one node. -/
theorem memBefore_le_spotNodes (P : Program) (A : Annotations) :
    memBefore P P.definitions.length ≤ Annotations.spotNodes P A := by
  unfold memBefore Annotations.spotNodes
  rw [List.take_length]
  have hz : (P.definitions.map fun D => D.members.length) =
      (P.definitions.zipIdx.map fun p => p.1.members.length) := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 P.definitions, List.map_map]
    rfl
  rw [hz]
  apply List.sum_le_sum
  intro p _
  calc p.1.members.length = (p.1.members.map fun _ => 1).sum := by simp
    _ ≤ (p.1.members.map fun m => (A.member p.2 m.label).size).sum :=
        List.sum_le_sum fun m _ => ann_size_pos _
    _ ≤ _ := Nat.le_add_right _ _

/-- The input of a plan and its tables give what `unit_vectors` needs. -/
theorem vEnv_of {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) {t : eval.context.Tables}
    (hT : TablesRep rp ra t) (hcnt : t.application_of.entries.val.length < 2 ^ 60)
    (req : eval.request.Request) : VEnv (RoomSpan.spanCtx rp ra t req) P A := by
  obtain ⟨hprog, hwp, hann, hwa, hP, hA⟩ := hin
  have hmax := room_usize_max hP.1
  have h1 := memBefore_le_spotNodes P A
  have h2 := hA.2.1
  unfold nameLimit at h2
  exact ⟨hprog, hP, hann, hwa, hT, appAgree_of (RoomSpan.spanCtx rp ra t req) hprog hwp.1 hT,
    by show t.application_of.entries.val.length + _ + 1 < Usize.max; omega⟩

/-- **`unit_span_fails`** decides `SpanFails`: the member at the index `i` of `d` is the first of
its label, holds amounts of a dimension, and its unit vectors fail the room of `member`. -/
theorem unit_span_fails_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A) (t : eval.context.Tables)
    (hT : TablesRep rp ra t) (hcnt : t.application_of.entries.val.length < 2 ^ 60)
    (req : eval.request.Request) (d i : Usize) (hd : d.val < P.definitions.length)
    (hi : i.val < RoomSpan.memLen P d.val) :
    plan.room.unit_span_fails (RoomSpan.spanCtx rp ra t req) d i ⦃ b =>
      (b = true ↔ RoomSpan.SpanFails P A d.val i.val) ⦄ := by
  have V := vEnv_of hin hT hcnt req
  have hprog := hin.1
  obtain ⟨rd, D, hrd, hD, hrep⟩ := RoomSpan.def_at rp P hprog d.val hd
  have hil : i.val < D.members.length := by
    unfold RoomSpan.memLen at hi; rw [hD] at hi; simpa using hi
  obtain ⟨mm, hmm⟩ : ∃ m, D.members[i.val]? = some m := ⟨_, List.getElem?_eq_getElem hil⟩
  obtain ⟨rm, hrm, hmrep⟩ := Lemma.Link.forall₂_getElem?' hrep.1 hmm
  unfold plan.room.unit_span_fails
  have hpd : (RoomSpan.spanCtx rp ra t req).program = rp := rfl
  rw [hpd, vec_index_ok hrd, bind_ok, vec_index_ok hrm, bind_ok]
  obtain ⟨b, hb, hbv⟩ := spec_imp_exists
    (is_first_member_spec hT.1 d i rm.label mm.label hrd hrep hmrep.1.1)
  have hfirst : eval.context.Ctx.is_first_member (RoomSpan.spanCtx rp ra t req) d rm.label i =
      ok b := hb
  rw [hfirst, bind_ok]
  have hnot : ¬ RoomSpan.SpanFails P A d.val i.val ↔
      ¬ (D.members.findIdx? (fun y => decide (y.label = mm.label)) = some i.val ∧
        ∃ dim, amountDim mm.ty = some dim ∧
          ¬ MemberRoom (unitVectors P A d.val mm.label dim) (unitTarget P A d.val mm.label dim)) := by
    unfold RoomSpan.SpanFails
    constructor
    · intro h ⟨hf, dim, hdm, hmr⟩
      exact h ⟨D, mm, dim, hD, hmm, hf, hdm, hmr⟩
    · rintro h ⟨D', m', dim, hD', hm', hf, hdm, hmr⟩
      rw [hD] at hD'
      obtain rfl := Option.some.inj hD'
      rw [hmm] at hm'
      obtain rfl := Option.some.inj hm'
      exact h ⟨hf, dim, hdm, hmr⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
    rw [hnot]
    rintro ⟨hf, -⟩
    exact absurd (hbv.mpr hf) (by simp)
  | true =>
    simp only [↓reduceIte]
    have hf := hbv.mp rfl
    rw [amount_dimension_eq, bind_ok]
    have hdr := amount_dimension_rep hmrep.2.1
    cases ho : rTyDim rm.ty with
    | none =>
      rw [ho] at hdr
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      rw [hnot]
      rintro ⟨-, dim, hdm, -⟩
      unfold DimOptRep at hdr
      rw [hdm] at hdr
      exact hdr
    | some dimv =>
      rw [ho] at hdr
      cases hdm : amountDim mm.ty with
      | none => rw [hdm] at hdr; exact hdr.elim
      | some Dm =>
        rw [hdm] at hdr
        dsimp only
        have hlab : rm.label.val = mm.label := hmrep.1.1
        have hmem : ∃ D' m', P.definitions[d.val]? = some D' ∧ D'.member rm.label.val = some m' := by
          refine ⟨D, ?_, hD, ?_⟩
          · exact (D.members.find? fun y => decide (y.label = rm.label.val)).get (by
              rw [List.find?_isSome]
              exact ⟨mm, List.mem_of_getElem? hmm, by simp [hlab]⟩)
          · simp [Definition.member]
        obtain ⟨u, hu, hu1, hu2, hu3⟩ := spec_imp_exists (unit_vectors_spec V d rm.label hmem
          (alloc.vec.Vec.deref dimv) (by rw [Proofs.deref_val]; exact hdr))
        rw [hu, bind_ok]
        rw [hlab] at hu1 hu2 hu3
        obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists (member_room_spec (alloc.vec.Vec.deref u.vectors)
          (alloc.vec.Vec.deref u.target) (by rw [Proofs.deref_val]; exact hu2)
          (by rw [Proofs.deref_val]; exact hu3) (unitVectors_width P A d.val mm.label Dm))
        rw [hb1, bind_ok, spec_ok]
        unfold RoomSpan.SpanFails
        constructor
        · intro hb
          refine ⟨D, mm, Dm, hD, hmm, hf, hdm, fun hr => ?_⟩
          have := hb1v.mpr hr
          simp [this] at hb
        · rintro ⟨D', m', dim, hD', hm', -, hdm', hmr⟩
          rw [hD] at hD'
          obtain rfl := Option.some.inj hD'
          rw [hmm] at hm'
          obtain rfl := Option.some.inj hm'
          rw [hdm] at hdm'
          obtain rfl := Option.some.inj hdm'
          have : b1 = false := by
            cases b1
            · rfl
            · exact absurd (hb1v.mp rfl) hmr
          simp [this]

/-- **`Decide.unitSpan`**: `unit_span_failures` lists each member whose unit vectors fail the room
of the Hermite normal form, once, and no other. -/
theorem unitSpan_proof : Decide.unitSpan := by
  intro rp ra P A hin
  obtain ⟨t, ht, hT, hcnt⟩ := tables_of_ok hin
  exact RoomSpan.unitSpan_of_fails rp ra P A hin t ht
    (fun req d i hd hi => unit_span_fails_spec rp ra P A hin t hT hcnt req d i hd hi)

end Lemma.Link.RoomUnit
