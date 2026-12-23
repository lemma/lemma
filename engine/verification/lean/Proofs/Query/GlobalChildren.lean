module
public import Proofs.Query.SizeWalkInputs
public import Proofs.Query.DirectInputs
public import Proofs.Query.RuleTry

public import Proofs.Query.GlobalMarks
public import Proofs.Query.WalkRows
public import Proofs.Query.RuleUnits
public import Proofs.Query.SiteWalk
public import Proofs.Plan.Pl2Occ

/-! **The children of an instance that the global walk finds** (`World::try_global_children`,
`world.rs`): the own places of a reached instance (`Own`), and an entry for every child (`GChild`),
with the place that the step to it reads. -/

@[expose] public section

open Classical

open Lemma.plan.occurrences.Direct.Insts
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Globals

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.Closure Lemma.Ir.Hnf
open Lemma.Link.RoomUnit (vals3)
open Lemma.Link.QueryWorld (slice_index_usize_ok mem_nameableUnits_def)

variable {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## Entries -/

theorem kids_mono {heap' : eval.heap.Heap} {ps' : List Place} (he : HeapExtends heap heap')
    (hp : ps <+: ps') {S0 : Place → Prop} {C : Instance → Place → Prop}
    {out : List eval.query.world.Reached} (h : Kids nodes heap ps S0 C out) :
    Kids nodes heap' ps' S0 C out := by
  refine ⟨fun x hx => ?_, fun J ρ hC => ?_⟩
  · obtain ⟨J, ρ, h1, h2, h3⟩ := h.1 x hx
    exact ⟨J, ρ, h1, heapExtends_instance he h2, h3.mono hp⟩
  · obtain ⟨x, hx, h1⟩ := h.2 J ρ hC
    exact ⟨x, hx, heapExtends_instance he h1⟩

theorem kids_congr {S0 : Place → Prop} {C C' : Instance → Place → Prop}
    {out : List eval.query.world.Reached} (h : Kids nodes heap ps S0 C out)
    (hC : ∀ J ρ, C' J ρ ↔ C J ρ) : Kids nodes heap ps S0 C' out := by
  refine ⟨fun x hx => ?_, fun J ρ h' => h.2 J ρ ((hC J ρ).mp h')⟩
  obtain ⟨J, ρ, h1, h2⟩ := h.1 x hx
  exact ⟨J, ρ, (hC J ρ).mpr h1, h2⟩

theorem kids_reads {S0 : Place → Prop} {C : Instance → Place → Prop}
    {out : List eval.query.world.Reached} (h : Kids nodes heap ps S0 C out) :
    ∀ a ∈ out, ReadsOk ps a.reads := by
  intro a ha
  obtain ⟨J, ρ, -, -, h⟩ := h.1 a ha
  exact ⟨_, h⟩

/-- Entries followed by copies of entries. -/
theorem kids_append {S0 : Place → Prop} {C C' : Instance → Place → Prop}
    {out ys add : List eval.query.world.Reached} (h : Kids nodes heap ps S0 C out)
    (h' : Kids nodes heap ps S0 C' add) (hy : List.Forall₂ (SameReached ps) ys add) :
    Kids nodes heap ps S0 (fun J ρ => C J ρ ∨ C' J ρ) (out ++ ys) := by
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨J, ρ, h1, h2⟩ := h.1 x hx
      exact ⟨J, ρ, Or.inl h1, h2⟩
    · obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
      obtain ⟨a, ha, hs⟩ := Lemma.Ir.forall₂_getElem? hy hk
      obtain ⟨J, ρ, h1, h2, h3⟩ := h'.1 a (List.mem_of_getElem? ha)
      exact ⟨J, ρ, Or.inr h1, by rw [hs.1]; exact h2, hs.2.congr fun σ => (h3.reads σ).symm⟩
  · rintro J ρ (hC | hC)
    · obtain ⟨x, hx, h1⟩ := h.2 J ρ hC
      exact ⟨x, List.mem_append_left _ hx, h1⟩
    · obtain ⟨a, ha, h1⟩ := h'.2 J ρ hC
      obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
      obtain ⟨y, hy', hs⟩ := Lemma.Link.forall₂_getElem?' hy hk
      exact ⟨y, List.mem_append_right _ (List.mem_of_getElem? hy'), by rw [hs.1]; exact h1⟩

/-! ## The edges -/

/-- The target of a site edge is a definition of the program. -/
theorem siteEdge_lt (hA : Accepted c.prog c.ann) {d f : Nat} {s : Segment}
    (h : SiteEdge c d s f) : f < c.prog.definitions.length := by
  refine QueryGraph.siteEdge_lt hA.hshaped hA.hscope hA.htyped (d := d) ?_
  rcases h with ⟨n, l, args, -, ha⟩ | ⟨l, D, m, -, hD, hm, hg, ht⟩
  · exact Or.inl ⟨n, l, args, ha⟩
  · exact Or.inr ⟨D, l, m, hD, hm, hg, ht⟩

/-- The definition at a site is a definition of the program. -/
theorem site_def_lt (hA : Accepted c.prog c.ann) {q : Key} {dd : Nat}
    (h : c.evidence.site q = some dd) : dd < c.prog.definitions.length := by
  have hS : Site c.prog c.evidence q dd := (c.sitesRight q dd).mp h
  cases hS with
  | root => exact hA.htyped.1
  | app _ ha =>
    obtain ⟨l, hl⟩ := ha
    exact siteEdge_lt hA (Or.inl ⟨_, l, _, rfl, hl⟩)
  | row _ hD hm hg ht _ => exact siteEdge_lt hA (Or.inr ⟨_, _, _, rfl, hD, hm, hg, ht⟩)

/-- The name of an application is below `nameLimit`. -/
theorem app_name_lt (hA : Shaped c.prog c.ann) (hrep : c.Fits) {d n f : Nat}
    {l : Option Nat} {args : List (Nat × Expr)}
    (h : c.evidence.application d n = some (l, .apply f n args)) : n < nameLimit := by
  have hx : (l, Expr.apply f n args) ∈ c.prog.applicationsAt c.ann d n := List.mem_of_mem_head? h
  obtain ⟨D, hD, r, hr, -, o, ho, -, he, -⟩ :=
    (Program.mem_applicationsAt hA (x := (l, Expr.apply f n args))).mp hx
  have hsub : o.1.Sub r.2.1 := Lemma.Link.occ_sub r.2.2 r.2.1 o ho
  have hH : c.prog.HasExpr o.1 := by
    refine ⟨D, List.mem_of_getElem? hD, ?_⟩
    unfold Definition.rootsOf at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
      exact Or.inl ⟨m, hm, hsub⟩
    · obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
      exact Or.inr ⟨t, ht, row, hrow, Or.inl hsub⟩
  have hN := hrep.1.2.1.2.2.2 _ hH
  rw [he] at hN
  exact hN.2.1

/-- What `leads_to` gives: which definitions lead to a unit. -/
def LeadsOk (c : Ctx) (d l : Nat) (leads : List Bool) : Prop :=
  leads.length = c.prog.definitions.length ∧ ∀ f, f < c.prog.definitions.length →
    (leads[f]? = some true ↔ LeadsTo (c.widening c.ann) d l f)

/-- The units of `nameable_units`. -/
def UnitsOk (c : Ctx) (d l : Nat) (units : List (Usize × Usize × Usize)) : Prop :=
  units.map vals3 = nameableUnits c.prog c.ann d l

/-- An edge with the part `s` from the definition `dd` to one that leads to a unit. -/
def EdgeLeads (c : Ctx) (d l dd : Nat) (s : Segment) : Prop :=
  ∃ f, SiteEdge c dd s f ∧ LeadsTo (c.widening c.ann) d l f

theorem appliesLead_iff (hA : Accepted c.prog c.ann) {d l : Nat} {leads : List Bool}
    (hL : LeadsOk c d l leads) (dd n : Nat) :
    AppliesLead c.prog c.ann leads dd n ↔ EdgeLeads c d l dd (.application n) := by
  constructor
  · rintro ⟨la, f, args, h1, h2⟩
    have he : SiteEdge c dd (.application n) f := Or.inl ⟨n, la, args, rfl, h1⟩
    exact ⟨f, he, (hL.2 f (siteEdge_lt hA he)).mp h2⟩
  · rintro ⟨f, he, hl⟩
    have h2 := (hL.2 f (siteEdge_lt hA he)).mpr hl
    rcases he with ⟨n', la, args, h, h1⟩ | ⟨_, _, _, h, -⟩
    · cases h
      exact ⟨la, f, args, h1, h2⟩
    · cases h

theorem rowLead_iff (hA : Accepted c.prog c.ann) {d l : Nat} {leads : List Bool}
    (hL : LeadsOk c d l leads) {dd lab : Nat} {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[dd]? = some D) (hm : D.member lab = some m) :
    RowLead leads m ↔ EdgeLeads c d l dd (.label lab) := by
  constructor
  · rintro ⟨f, h1, h2, h3⟩
    have he : SiteEdge c dd (.label lab) f := Or.inr ⟨lab, D, m, rfl, hD, hm, h3, h1⟩
    exact ⟨f, he, (hL.2 f (siteEdge_lt hA he)).mp h2⟩
  · rintro ⟨f, he, hl⟩
    have h2 := (hL.2 f (siteEdge_lt hA he)).mpr hl
    obtain ⟨h3, h1⟩ := siteEdge_label_ty (w := c.widening c.ann) hD hm he
    exact ⟨f, h1, h2, h3⟩

/-! ## The sizes -/

theorem site_size_expr (hS : Setup c c.ann) (hrep : c.Fits)
    (A1 : At nodes c (wide c) R E id.val π pi W heap ps)
    {x1 x2 x3 : Usize} {d l : Nat}
    (hmem : vals3 (x1, x2, x3) ∈ nameableUnits c.prog c.ann d l) :
    eval.context.Ctx.size_of_expr W.ctx x2 x3 ⦃ ex =>
      ExprRep nodes ex.val (.sizeOf x2.val x3.val) ⦄ := by
  obtain ⟨D, hD, ⟨t, ht, e1, row, hrow, e2⟩, hsz⟩ := mem_nameableUnits_def hmem
  have hN := (hrep.1.2.1.2.2.1 D (List.mem_of_getElem? hD)).2.2 t ht
  simp only [vals3] at hD e1 e2 hsz
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsz
  obtain ⟨D', hD', hsz⟩ := Option.bind_eq_some_iff.mp he
  have hprog := (A1.env (stage_wide hS)).agree.prog
  obtain ⟨y, mU, uU, hy, hmU, huU⟩ :=
    sizeNodes_of_program (c := c) hprog _ D' _ _ e hD' hsz
  have hmr : NatRep x2 x2.val := ⟨rfl, by rw [e1]; exact hN.1⟩
  have hur : NatRep x3 x3.val := ⟨rfl, by rw [e2]; exact hN.2 row hrow⟩
  refine spec_mono (size_of_expr_rep (A1.env (stage_wide hS)).agree.tables hmr hur
    ⟨y, .sizeOf hy hmU huU⟩) ?_
  intro ex hex
  rwa [A1.known.core.nodesEq] at hex

/-- **`World::site_sizes`**: the places of the sizes of the units of the definition of an
instance. -/
theorem site_sizes_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) {i sd : Usize} {I : Instance}
    (hI : InstanceRep nodes heap i.val I) (hsd : sd.val = I.definition) {d l : Nat}
    {units : Slice (Usize × Usize × Usize)} (hu : UnitsOk c d l units.val)
    {mine : eval.query.table.IdSet} {T : Place → Prop} (hm : PlacesOf ps mine T) :
    eval.query.world.World.site_sizes Lemma_irEvalQueryWorldRoundBuffer W heap i sd units mine () ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        PlacesOf ps' r.2.2.2.1 fun σ => T σ ∨ ∃ m u,
          (I.definition, m, u) ∈ nameableUnits c.prog c.ann d l ∧
            σ = ⟨I.sizeFrame, .sizeOf m u⟩ ⦄ := by
  have hmax := units.property
  unfold eval.query.world.World.site_sizes eval.query.world.World.site_sizes_loop
  apply loop.spec_decr_nat
    (measure := fun x => units.val.length - x.2.2.2.2.val)
    (inv := fun x => ∃ ps1 n, x.2.2.2.2.val ≤ units.val.length ∧
      Move nodes c (wide c) id.val W heap ps x.1 x.2.1 ps1 n ∧ Known nodes c (wide c) R E id.val x.1 x.2.1 ps1 ∧
      PlacesOf ps1 x.2.2.1 fun σ => T σ ∨ ∃ m u,
        (I.definition, m, u) ∈ (units.val.take x.2.2.2.2.val).map vals3 ∧
          σ = ⟨I.sizeFrame, .sizeOf m u⟩)
  · rintro ⟨W1, heap1, mine1, ⟨⟩, j⟩ ⟨ps1, n, hj, M, K, h⟩
    dsimp only at hj M K h ⊢
    unfold eval.query.world.World.site_sizes_loop.body
    simp only [Lemma.Link.WorldStorage.try_size_eq,
      Std.bind_assoc,
      uncurry,
      bind_ok]
    by_cases hlt : j < Slice.len units
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < units.val.length := by simpa using hlt
      obtain ⟨x, hx⟩ : ∃ x, units.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [slice_index_usize_ok _ _ hx, bind_ok]
      obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨j2, hj2, hj2v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj2' : j2.val = j.val + 1 := by simpa using hj2v
      have htake : (units.val.take j2.val).map vals3 =
          (units.val.take j.val).map vals3 ++ [(x1.val, x2.val, x3.val)] := by
        rw [hj2', List.take_add_one, hx]
        simp [vals3]
      simp only [uncurry]
      by_cases hs : x1 = sd
      · simp only [hs, ↓reduceIte]
        have A1 := A.next M K
        have hmem : vals3 (x1, x2, x3) ∈ nameableUnits c.prog c.ann d l := by
          rw [← hu]
          exact List.mem_map_of_mem (List.mem_of_getElem? hx)
        refine spec_bind (site_size_expr hS hrep A1 hmem) ?_
        intro ex hex
        refine spec_bind (size_read_spec A1 (heapExtends_instance M.step.heap hI) hex h) ?_
        rintro ⟨r, W2, heap2, mine2⟩ hr
        simp only
        cases r with
        | Err h =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
          exact hr.err.after M
        | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hj2, spec_ok]
        obtain ⟨ps2, k, M2, K2, -, h2⟩ := hr
        refine ⟨⟨ps2, _, by omega, M.trans M2, K2, h2.congr fun σ => ?_⟩, by omega⟩
        rw [htake]
        have hd1 : x1.val = I.definition := by rw [hs]; exact hsd
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, or_assoc]
        refine or_congr Iff.rfl ?_
        constructor
        · rintro ⟨m, u, h1 | ⟨-, rfl, rfl⟩, h3⟩
          · exact Or.inl ⟨m, u, h1, h3⟩
          · exact Or.inr h3
        · rintro (⟨m, u, h1, h3⟩ | h3)
          · exact ⟨m, u, Or.inl h1, h3⟩
          · exact ⟨_, _, Or.inr ⟨hd1.symm, rfl, rfl⟩, h3⟩
      · simp only [hs, ↓reduceIte, hj2, bind_ok, spec_ok]
        refine ⟨⟨ps1, n, by omega, M, K, h.congr fun σ => ?_⟩, by omega⟩
        rw [htake]
        have hd1 : x1.val ≠ I.definition := fun e => hs (UScalar.eq_of_val_eq (e.trans hsd.symm))
        refine or_congr Iff.rfl ?_
        constructor
        · rintro ⟨m, u, h1, h3⟩
          rcases List.mem_append.mp h1 with h1 | h1
          · exact ⟨m, u, h1, h3⟩
          · simp only [List.mem_singleton, Prod.mk.injEq] at h1
            exact absurd h1.1.symm hd1
        · rintro ⟨m, u, h1, h3⟩
          exact ⟨m, u, List.mem_append_left _ h1, h3⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : units.val.length ≤ j.val := by simpa using hlt
      rw [List.take_of_length_le hge, hu] at h
      exact ⟨ps1, n, M, K, h⟩
  · exact ⟨ps, 0, by simp, A.refl, A.known, hm.congr fun σ => by simp⟩

/-! ## The applications -/

/-- The bound of the entries of a loop: those before the last round are within `storage::room`. -/
abbrev KidsRoom (n : Nat) : Prop := n ≤ Usize.max / 4 + 2 ^ 21

/-- **`World::global_apps`**: the instances at the applications of a reached instance that lead to
a unit. -/
theorem global_apps_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key}
    {I : Instance} {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs)
    {s : eval.query.world.Reached} (hs : InstanceRep nodes heap s.«instance».val I)
    (hr : PlacesOf ps s.reads fun _ => False) {sd : Usize} (hsd : sd.val = I.definition) {d l : Nat}
    {leads : Slice Bool} (hL : LeadsOk c d l leads.val) :
    eval.query.world.World.global_apps Lemma_irEvalQueryWorldRoundBuffer W heap sd s leads (alloc.vec.Vec.new _) () ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        Kids nodes r.2.2.1 ps' (fun _ => False) (fun J ρ => ∃ n,
          EdgeLeads c d l I.definition (.application n) ∧
          AppChild (c.widening c.ann) P I n J ρ) r.2.2.2.1.val ∧ KidsRoom r.2.2.2.1.val.length ⦄ := by
  have hbig := usize_big
  have hacc : Accepted c.prog c.ann := hS.planned.toAccepted
  have hctx : CtxRep W.ctx heap c := A.known.core.ctx
  have hV := RoomUnit.vEnv_of_rep hctx A.known.core.wfCtx hrep hS.planned.hshaped
  have hentry := hV.app.entry
  unfold eval.query.world.World.global_apps
  simp only
  generalize hes : W.ctx.tables.application_of.entries = es at hentry ⊢
  have hesmax := alloc.vec.Vec.len_ineq es
  have hctxeq : ({ program := W.ctx.program, annotations := W.ctx.annotations, tables :=
      { members := W.ctx.tables.members, measure_tables := W.ctx.tables.measure_tables,
        unit_rows := W.ctx.tables.unit_rows, size_of := W.ctx.tables.size_of,
        application_of := { entries := es, slots := W.ctx.tables.application_of.slots },
        applications := W.ctx.tables.applications, member_anns := W.ctx.tables.member_anns,
        unit_ranks := W.ctx.tables.unit_ranks }, request := W.ctx.request } :
      eval.context.Ctx) = W.ctx := by
    rw [← hes]
  unfold eval.query.world.World.global_apps_loop
  apply loop.spec_decr_nat
    (measure := fun x => es.val.length - x.2.2.2.2.val)
    (inv := fun x => ∃ ps1 n, x.2.2.2.2.val ≤ es.val.length ∧
      Move nodes c (wide c) id.val W heap ps x.1 x.2.1 ps1 n ∧ Known nodes c (wide c) R E id.val x.1 x.2.1 ps1 ∧
      Kids nodes x.2.1 ps1 (fun _ => False) (fun J ρ => ∃ e ∈ es.val.take x.2.2.2.2.val,
        e.key.1.val = I.definition ∧
        EdgeLeads c d l I.definition (.application e.key.2.1.val) ∧
        AppChild (c.widening c.ann) P I e.key.2.1.val J ρ) x.2.2.1.val ∧
      KidsRoom x.2.2.1.val.length)
  · rintro ⟨W1, heap1, out, ⟨⟩, j⟩ ⟨ps1, n, hj, M, K, hk, hol⟩
    dsimp only at hj M K hk hol ⊢
    unfold eval.query.world.World.global_apps_loop.body
    have hlen : (alloc.vec.Vec.len es).val = es.val.length := by simp
    by_cases hlt : j < alloc.vec.Vec.len es
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < es.val.length := by simpa using hlt
      obtain ⟨e, he⟩ : ∃ e, es.val[j.val]? = some e := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [HeapSpec.vec_index_ok he, bind_ok]
      obtain ⟨j2, hj2, hj2v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj2' : j2.val = j.val + 1 := by simpa using hj2v
      have htake : es.val.take j2.val = es.val.take j.val ++ [e] := by
        rw [hj2', List.take_add_one, he]; rfl
      -- an entry that gives nothing
      have hskip : (¬ (e.key.1.val = I.definition ∧
          EdgeLeads c d l I.definition (.application e.key.2.1.val))) →
          Kids nodes heap1 ps1 (fun _ => False) (fun J ρ => ∃ e ∈ es.val.take j2.val,
            e.key.1.val = I.definition ∧
            EdgeLeads c d l I.definition (.application e.key.2.1.val) ∧
            AppChild (c.widening c.ann) P I e.key.2.1.val J ρ) out.val := by
        intro hno
        refine kids_congr hk fun J ρ => ?_
        rw [htake]
        constructor
        · rintro ⟨e', h1, h2, h3, h4⟩
          rcases List.mem_append.mp h1 with h1 | h1
          · exact ⟨e', h1, h2, h3, h4⟩
          · rw [List.mem_singleton] at h1
            subst h1
            exact absurd ⟨h2, h3⟩ hno
        · rintro ⟨e', h1, h⟩
          exact ⟨e', List.mem_append_left _ h1, h⟩
      rcases hkey : e.key with ⟨k1, k2, k3⟩
      rw [hkey] at hskip
      simp only [uncurry]
      by_cases h1 : k1 = sd
      · simp only [h1, ↓reduceIte, hctxeq]
        have hk1 : k1.val = I.definition := by rw [h1]; exact hsd
        refine spec_bind (applies_lead_spec hV.app sd k2 leads ?_) ?_
        · intro la f args hap
          rw [hL.1]
          exact siteEdge_lt hacc (Or.inl ⟨k2.val, la, args, rfl, hap⟩)
        intro b hb
        rw [appliesLead_iff hacc hL, hsd] at hb
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hj2, bind_ok, spec_ok]
          refine ⟨⟨ps1, n, by omega, M, K, hskip ?_, hol⟩, by omega⟩
          rintro ⟨-, h⟩
          simpa using hb.mpr h
        | true =>
          simp only [↓reduceIte]
          have hE := hb.mp rfl
          have A1 := A.next M K
          refine spec_bind (world_room_spec K.core) ?_
          intro r0 hr0
          cases r0 with
          | Err h =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
            subst hr0
            rfl
          | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          refine spec_bind (table_room_spec _) ?_
          intro r1 hr1
          cases r1 with
          | Err h =>
            simp only [bind_ok, from_halt, spec_ok]
            subst hr1
            rfl
          | Ok _ =>
          simp only [bind_ok]
          have hol1 : out.val.length ≤ heapRoom := by simpa using hr1
          have hk2 : NatRep k2 k2.val := by
            obtain ⟨f, he, -⟩ := hE
            rcases he with ⟨n', la, args, h, h2⟩ | ⟨_, _, _, h, -⟩
            · cases h
              exact ⟨rfl, app_name_lt hacc.hshaped hrep h2⟩
            · cases h
          simp only [Lemma.Link.WorldStorage.try_app_eq,
            Lemma.Size.direct_push_reached,
            Std.bind_assoc,
            uncurry,
            bind_ok,
            eval.query.astep.lists.allocated]
          refine spec_bind (app_children_spec hS hrep A1 (hr0.1.mono (by omega)) hnl hi
            (heapExtends_instance M.step.heap hs) (hr.mono M.step.places) hk2) ?_
          rintro ⟨r, W2, heap2⟩ hq
          simp only
          cases r with
          | Err h =>
            simp only [bind_ok, from_halt, spec_ok]
            exact hq.err.after M
          | Ok t =>
          simp only [bind_ok]
          obtain ⟨ps2, k, M2, K2, -, -, hk2', htl⟩ := hq
          dsimp only at M2 K2 hk2' htl
          have hdv : (alloc.vec.Vec.deref t).val = t.val := by simp [alloc.vec.Vec.deref]
          refine spec_bind (push_reached_spec out (alloc.vec.Vec.deref t)
            (by rw [hdv]; exact kids_reads hk2') K2.core.placesRoom (by rw [hdv]; omega)) ?_
          rintro out2 ⟨ys, ho2, hys⟩
          rw [hdv] at hys
          rw [hj2, bind_ok, spec_ok]
          refine ⟨⟨ps2, _, by dsimp only; omega, M.trans M2, K2, ?_, ?_⟩, by dsimp only; omega⟩
          · dsimp only
            rw [ho2]
            refine kids_congr (kids_append (kids_mono M2.step.heap M2.step.places hk) hk2' hys)
              fun J ρ => ?_
            rw [htake]
            constructor
            · rintro ⟨e', g1, g2, g3, g4⟩
              rcases List.mem_append.mp g1 with g1 | g1
              · exact Or.inl ⟨e', g1, g2, g3, g4⟩
              · rw [List.mem_singleton] at g1
                subst g1
                rw [hkey] at g4
                exact Or.inr g4
            · rintro (⟨e', g1, g⟩ | g)
              · exact ⟨e', List.mem_append_left _ g1, g⟩
              · refine ⟨e, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
                rw [hkey]
                exact ⟨hk1, hE, g⟩
          · have := hys.length_eq
            dsimp only [KidsRoom]
            rw [ho2, List.length_append]
            omega
      · simp only [h1, ↓reduceIte, hj2, bind_ok, spec_ok]
        refine ⟨⟨ps1, n, by omega, M, K, hskip ?_, hol⟩, by omega⟩
        rintro ⟨h, -⟩
        exact h1 (UScalar.eq_of_val_eq (h.trans hsd.symm))
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : es.val.length ≤ j.val := by simpa using hlt
      rw [List.take_of_length_le hge] at hk
      refine ⟨ps1, n, M, K, kids_congr hk fun J ρ => ?_, hol⟩
      constructor
      · rintro ⟨m, h1, h2⟩
        obtain ⟨f, h3, -⟩ := _root_.id h1
        rcases h3 with ⟨n', la, args, h, h3⟩ | ⟨_, _, _, h, -⟩
        · cases h
          obtain ⟨e, he, e1, e2⟩ := hentry _ _ _ _ h3
          exact ⟨e, he, e1, by rw [e2]; exact h1, by rw [e2]; exact h2⟩
        · cases h
      · rintro ⟨e, -, -, h1, h2⟩
        exact ⟨_, h1, h2⟩
  · exact ⟨ps, 0, by simp, A.refl, A.known, Kids.none (by simp), by simp [alloc.vec.Vec.new]⟩

/-! ## The rows -/

/-- The member `lab` of the definition `D`, the first of its label, at the position `mi`, whose rows
lead to a unit. -/
def RowsAt (c : Ctx) (d l dd : Nat) (D : Definition) (mi lab : Nat) : Prop :=
  D.members.findIdx? (fun y => decide (y.label = lab)) = some mi ∧
    EdgeLeads c d l dd (.label lab)

/-- The list of rows of the member `lab` of an instance, when reading a unit along a path reads
it. -/
def ListRead (w : World) (I : Instance) (D : Definition) (lab : Nat) (σ : Place) : Prop :=
  ∃ m, D.member lab = some m ∧ w.RowsRead I lab m ∧ σ = ⟨I.frame lab, m.expr⟩

/-- **`World::global_rows`**: the rows of the member at `mi`, when it is the first of its label and
its rows lead to a unit, and its list. -/
theorem global_rows_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (hfit : Fit heap 0)
    (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key}
    {I : Instance} {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs) {i mi : Usize}
    (hI : InstanceRep nodes heap i.val I) {D : Definition}
    (hD : c.prog.definitions[I.definition]? = some D) (hmi : mi.val < D.members.length) {d l : Nat}
    {leads : Slice Bool} (hL : LeadsOk c d l leads.val) {mine : eval.query.table.IdSet}
    {T : Place → Prop} (hm : PlacesOf ps mine T) :
    eval.query.world.World.global_rows Lemma_irEvalQueryWorldRoundBuffer W heap i mi leads mine () ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun t ps' =>
        PlacesOf ps' r.2.2.2.1 (fun σ => T σ ∨ ∃ lab, RowsAt c d l I.definition D mi.val lab ∧
          ListRead (c.widening c.ann) I D lab σ) ∧
        Kids nodes r.2.2.1 ps' (fun _ => False) (fun J ρ => ∃ lab,
          RowsAt c d l I.definition D mi.val lab ∧
          RowChild (c.widening c.ann) P I lab none J ρ) t.val ∧
        t.val.length ≤ heapRoom + 1 ⦄ := by
  have hacc : Accepted c.prog c.ann := hS.planned.toAccepted
  have hag := (A.env (stage_wide hS)).agree
  unfold eval.query.world.World.global_rows
  refine spec_bind (gv_instance_definition hI) ?_
  intro dd hdd
  have hdd' : dd.val = I.definition := hdd.1
  refine spec_bind (member_at_spec hag.prog hag.tables dd mi (D := D) (by rw [hdd']; exact hD) hmi
    leads) ?_
  rintro ⟨lab, lead, first⟩ ⟨mm, hmm, hlab, hlead, hfirst⟩
  dsimp only at hlab hlead hfirst
  simp only [uncurry]
  have huniq : ∀ lab' : Nat, RowsAt c d l I.definition D mi.val lab' → lab' = lab.val := by
    rintro lab' ⟨h, -⟩
    obtain ⟨hlt, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    have h2 : D.members[mi.val] = mm :=
      Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hmm)
    rw [h2] at h1
    rw [hlab]
    exact (of_decide_eq_true h1).symm
  -- a member that gives nothing
  have hnone : (¬ ∃ lab, RowsAt c d l I.definition D mi.val lab) →
      eval.query.world.World.first_rows Lemma_irEvalQueryWorldRoundBuffer W heap i lab false mine () ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun t ps' =>
        PlacesOf ps' r.2.2.2.1 (fun σ => T σ ∨ ∃ lab, RowsAt c d l I.definition D mi.val lab ∧
          ListRead (c.widening c.ann) I D lab σ) ∧
        Kids nodes r.2.2.1 ps' (fun _ => False) (fun J ρ => ∃ lab,
          RowsAt c d l I.definition D mi.val lab ∧
          RowChild (c.widening c.ann) P I lab none J ρ) t.val ∧
        t.val.length ≤ heapRoom + 1 ⦄ := by
    intro hno
    unfold eval.query.world.World.first_rows
    simp only [Lemma.Size.direct_rows_place,
      Std.bind_assoc,
      uncurry,
      bind_ok,
      eval.query.astep.lists.allocated,
      Lemma.Link.QueryWorld.branch_ok']
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine A.ok ⟨hm.congr fun σ => ⟨fun h => h.elim _root_.id ?_, Or.inl⟩,
      Kids.none ?_, by simp [alloc.vec.Vec.new]⟩
    · rintro ⟨lab, h, -⟩
      exact absurd ⟨lab, h⟩ hno
    · rintro J ρ ⟨lab, h, -⟩
      exact hno ⟨lab, h⟩
  cases first with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine hnone ?_
    rintro ⟨lab', h⟩
    have e := huniq _ h
    have := hfirst.mpr (by rw [← hlab, ← e]; exact h.1)
    simp at this
  | true =>
  simp only [↓reduceIte]
  have hfx := hfirst.mp rfl
  have hmem : D.member lab.val = some mm := by
    unfold Definition.member
    rw [hlab, List.find?_eq_bind_findIdx?_getElem?, hfx]
    exact hmm
  rw [rowLead_iff hacc hL hD hmem] at hlead
  cases lead with
  | false =>
    refine hnone ?_
    rintro ⟨lab', h⟩
    have e := huniq _ h
    have := hlead.mpr (by rw [← e]; exact h.2)
    simp at this
  | true =>
  have hE := hlead.mp rfl
  have hat : RowsAt c d l I.definition D mi.val lab.val := ⟨by rw [hlab]; exact hfx, hE⟩
  have hiff : ∀ {Q : Nat → Prop}, (∃ lab, RowsAt c d l I.definition D mi.val lab ∧ Q lab) ↔
      Q lab.val := by
    intro Q
    constructor
    · rintro ⟨lab', h, hQ⟩
      rw [huniq _ h] at hQ
      exact hQ
    · exact fun h => ⟨_, hat, h⟩
  have hl : NatRep lab lab.val := by
    refine ⟨rfl, ?_⟩
    rw [hlab]
    exact ((hrep.1.2.1.2.2.1 D (List.mem_of_getElem? hD)).1 mm (List.mem_of_getElem? hmm)).1
  simp only [hiff]
  unfold eval.query.world.World.first_rows
  simp only [Lemma.Size.direct_rows_place,
    Std.bind_assoc,
    uncurry,
    bind_ok,
    eval.query.astep.lists.allocated,
    Lemma.Link.QueryWorld.branch_ok']
  simp only [↓reduceIte]
  refine spec_bind (rows_place_spec hS A (hfit.mono (by omega)) hI hl) ?_
  rintro ⟨o, heap1⟩ ⟨hg1, ho⟩
  dsimp only at hg1 ho
  obtain ⟨M1, A1⟩ := A.grew hg1
  simp only
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨ps, 0, M1, A1.known, hm.congr fun σ => ⟨fun h => h.elim _root_.id ?_, Or.inl⟩,
      Kids.none ?_, by simp [alloc.vec.Vec.new]⟩
    · rintro ⟨m, h1, h2, -⟩
      exact absurd h2 (ho D m hD h1)
    · rintro J ρ ⟨D', m, j, h1, h2, h3, -⟩
      exact ho D' m h1 h2 h3
  | some p =>
  obtain ⟨D', m, hD', hmm', hrr, hp⟩ := ho
  rw [hD] at hD'
  cases hD'
  rw [hmem] at hmm'
  cases hmm'
  simp only
  unfold eval.query.world.World.lead_rows
  simp only [Lemma.Link.WorldStorage.try_insert_eq,
    Lemma.Link.QueryTable.direct_new_ids,
    Lemma.Link.WorldStorage.try_row_eq,
    Std.bind_assoc,
    uncurry,
    bind_ok,
    eval.query.astep.lists.allocated,
    Lemma.Link.QueryWorld.branch_ok']
  refine spec_bind (insert_id_spec A1 hp hm) ?_
  rintro ⟨r, W2, mine2⟩ hr
  simp only
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hr.err.after M1
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ps2, n2, M2, K2, hm2⟩ := hr
  dsimp only at M2 K2 hm2
  have A2 := A1.next M2 K2
  refine spec_bind idSet_new_spec ?_
  intro s0 hs0
  refine spec_bind (row_children_spec hS A2 ((hfit.grew hg1).mono (by omega)) hnl hi
    (s := { «instance» := i, reads := s0 }) (heapExtends_instance hg1.1 hI) (PlacesOf.empty hs0) hl
    ?_ none) ?_
  · intro D' m' h1 h2 _
    rw [hD] at h1
    cases h1
    rw [hmem] at h2
    cases h2
    obtain ⟨f, he, -⟩ := hE
    exact ⟨f, (siteEdge_label_ty (w := c.widening c.ann) hD hmem he).2⟩
  rintro ⟨r, W3, heap3⟩ hr
  simp only [spec_ok]
  cases r with
  | Err h => exact hr.err.after (M1.trans M2)
  | Ok t =>
  obtain ⟨ps3, n3, M3, K3, -, -, hk, hl3⟩ := hr
  dsimp only at M3 K3 hk hl3
  refine ⟨ps3, _, (M1.trans M2).trans M3, K3, (hm2.mono M3.step.places).congr fun σ => ?_,
    hk, hl3⟩
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨_, hmem, hrr, h⟩⟩
  rintro ⟨m', h1, -, h2⟩
  rw [hmem] at h1
  cases h1
  exact h2

/-- **`World::global_member_rows`**: the rows of the members of a reached instance that lead to a
unit, and their lists. -/
theorem global_member_rows_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key}
    {I : Instance} {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs) {i sd : Usize}
    (hI : InstanceRep nodes heap i.val I) (hsd : sd.val = I.definition) {D : Definition}
    (hD : c.prog.definitions[I.definition]? = some D) {d l : Nat}
    {leads : Slice Bool} (hL : LeadsOk c d l leads.val) {mine : eval.query.table.IdSet}
    {T : Place → Prop} (hm : PlacesOf ps mine T) :
    eval.query.world.World.global_member_rows Lemma_irEvalQueryWorldRoundBuffer W heap i sd leads mine () ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun t ps' =>
        PlacesOf ps' r.2.2.2.1 (fun σ => T σ ∨ ∃ lab, EdgeLeads c d l I.definition (.label lab) ∧
          ListRead (c.widening c.ann) I D lab σ) ∧
        Kids nodes r.2.2.1 ps' (fun _ => False) (fun J ρ => ∃ lab,
          EdgeLeads c d l I.definition (.label lab) ∧
          RowChild (c.widening c.ann) P I lab none J ρ) t.val ∧ KidsRoom t.val.length ⦄ := by
  have hbig := usize_big
  have hag := (A.env (stage_wide hS)).agree
  unfold eval.query.world.World.global_member_rows
  refine spec_bind (member_count_spec hag.prog sd (D := D) (by rw [hsd]; exact hD)) ?_
  intro count hcount
  unfold eval.query.world.World.global_member_rows_loop
  apply loop.spec_decr_nat
    (measure := fun x => count.val - x.2.2.2.2.2.val)
    (inv := fun x => ∃ ps1 n, x.2.2.2.2.2.val ≤ count.val ∧
      Move nodes c (wide c) id.val W heap ps x.1 x.2.1 ps1 n ∧ Known nodes c (wide c) R E id.val x.1 x.2.1 ps1 ∧
      PlacesOf ps1 x.2.2.1 (fun σ => T σ ∨ ∃ mi lab, mi < x.2.2.2.2.2.val ∧
        RowsAt c d l I.definition D mi lab ∧ ListRead (c.widening c.ann) I D lab σ) ∧
      Kids nodes x.2.1 ps1 (fun _ => False) (fun J ρ => ∃ mi lab, mi < x.2.2.2.2.2.val ∧
        RowsAt c d l I.definition D mi lab ∧
        RowChild (c.widening c.ann) P I lab none J ρ) x.2.2.2.2.1.val ∧
      KidsRoom x.2.2.2.2.1.val.length)
  · rintro ⟨W1, heap1, mine1, ⟨⟩, out, j⟩ ⟨ps1, n, hj, M, K, hm1, hk, hol⟩
    dsimp only at hj M K hm1 hk hol ⊢
    unfold eval.query.world.World.global_member_rows_loop.body
    by_cases hlt : j < count
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < count.val := by simpa using hlt
      have A1 := A.next M K
      refine spec_bind (world_room_spec K.core) ?_
      intro r0 hr0
      cases r0 with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        subst hr0
        rfl
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      refine spec_bind (table_room_spec _) ?_
      intro r1 hr1
      cases r1 with
      | Err h =>
        simp only [bind_ok, from_halt, spec_ok]
        subst hr1
        rfl
      | Ok _ =>
      simp only [bind_ok]
      have hol1 : out.val.length ≤ heapRoom := by simpa using hr1
      refine spec_bind (global_rows_spec hS hrep A1 hr0.1 hnl hi
        (heapExtends_instance M.step.heap hI) hD (by omega) hL hm1) ?_
      rintro ⟨r, W2, heap2, mine2, ⟨⟩⟩ hq
      simp only [uncurry]
      cases r with
      | Err h =>
        simp only [bind_ok, from_halt, spec_ok]
        exact hq.err.after M
      | Ok t =>
      simp only [bind_ok]
      obtain ⟨ps2, k, M2, K2, hm2, hk2, htl⟩ := hq
      dsimp only at M2 K2 hm2 hk2 htl
      have hdv : (alloc.vec.Vec.deref t).val = t.val := by simp [alloc.vec.Vec.deref]
      simp only [Lemma.Size.direct_push_reached,Std.bind_assoc,uncurry,bind_ok,
        eval.query.astep.lists.allocated]
      refine spec_bind (push_reached_spec out (alloc.vec.Vec.deref t)
        (by rw [hdv]; exact kids_reads hk2) K2.core.placesRoom (by rw [hdv]; omega)) ?_
      rintro out2 ⟨ys, ho2, hys⟩
      rw [hdv] at hys
      have hcmax : count.val ≤ Usize.max := by scalar_tac
      obtain ⟨j2, hj2, hj2v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj2' : j2.val = j.val + 1 := by simpa using hj2v
      have hsplit : ∀ {Q : Nat → Prop}, (∃ mi lab, mi < j2.val ∧
          RowsAt c d l I.definition D mi lab ∧ Q lab) ↔
          (∃ mi lab, mi < j.val ∧ RowsAt c d l I.definition D mi lab ∧ Q lab) ∨
            ∃ lab, RowsAt c d l I.definition D j.val lab ∧ Q lab := by
        intro Q
        constructor
        · rintro ⟨mi, lab, h1, h2⟩
          by_cases h : mi = j.val
          · subst h; exact Or.inr ⟨lab, h2⟩
          · exact Or.inl ⟨mi, lab, by omega, h2⟩
        · rintro (⟨mi, lab, h1, h2⟩ | ⟨lab, h2⟩)
          · exact ⟨mi, lab, by omega, h2⟩
          · exact ⟨_, lab, by omega, h2⟩
      rw [hj2, bind_ok, spec_ok]
      refine ⟨⟨ps2, _, by dsimp only; omega, M.trans M2, K2, hm2.congr fun σ => ?_, ?_, ?_⟩,
        by dsimp only; omega⟩
      · dsimp only
        rw [hsplit, or_assoc]
      · dsimp only
        rw [ho2]
        exact kids_congr (kids_append (kids_mono M2.step.heap M2.step.places hk) hk2 hys)
          fun J ρ => hsplit
      · have := hys.length_eq
        dsimp only [KidsRoom]
        rw [ho2, List.length_append]
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : count.val ≤ j.val := by simpa using hlt
      have hall : ∀ {Q : Nat → Prop}, (∃ mi lab, mi < j.val ∧
          RowsAt c d l I.definition D mi lab ∧ Q lab) ↔
          ∃ lab, EdgeLeads c d l I.definition (.label lab) ∧ Q lab := by
        intro Q
        constructor
        · rintro ⟨mi, lab, -, h2, h3⟩
          exact ⟨lab, h2.2, h3⟩
        · rintro ⟨lab, h2, h3⟩
          obtain ⟨f, he, hf⟩ := _root_.id h2
          rcases he with ⟨_, _, _, h, -⟩ | ⟨lab', D', m, h, hD', hm', -⟩
          · cases h
          cases h
          rw [hD] at hD'
          cases hD'
          have h4 := List.find?_eq_bind_findIdx?_getElem? (xs := D.members)
            (p := fun y => decide (y.label = lab))
          rw [show D.members.find? (fun y => decide (y.label = lab)) = some m from hm'] at h4
          obtain ⟨mi, h5, h6⟩ := Option.bind_eq_some_iff.mp h4.symm
          have h7 := (List.getElem?_eq_some_iff.mp h6).1
          exact ⟨mi, lab, by omega, ⟨h5, h2⟩, h3⟩
      exact ⟨ps1, n, M, K, hm1.congr fun σ => by rw [hall],
        kids_congr hk fun J ρ => hall.symm, hol⟩
  · exact ⟨ps, 0, by simp, A.refl, A.known, hm.congr fun σ => by simp, Kids.none (by simp),
      by simp [alloc.vec.Vec.new]⟩

/-! ## `try_global_children` -/

/-- **`World::try_global_children`**: the own places of a reached instance, and an entry for every
child of it. -/
theorem global_children_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key}
    {I : Instance} {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs) {i : Usize}
    (hI : InstanceRep nodes heap i.val I) {d l : Nat}
    {units : Slice (Usize × Usize × Usize)} (hu : UnitsOk c d l units.val)
    {leads : Slice Bool} (hL : LeadsOk c d l leads.val) {mine : eval.query.table.IdSet}
    (hm : PlacesOf ps mine fun _ => False) :
    eval.query.world.World.try_global_children Lemma_irEvalQueryWorldRoundBuffer W heap i units leads mine () ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun t ps' =>
        PlacesOf ps' r.2.2.2.1 (Own (c.widening c.ann) d l I) ∧
        Kids nodes r.2.2.1 ps' (fun _ => False) (GChild (c.widening c.ann) d l I) t.val ∧
        t.val.length ≤ Usize.max / 2 + 2 ^ 22 ⦄ := by
  have hbig := usize_big
  obtain ⟨D, hD⟩ : ∃ D, c.prog.definitions[I.definition]? = some D := by
    have hlt := site_def_lt hS.planned.toAccepted
      (Walk.ainst_site (planned_of hS) hS.intake hi)
    exact ⟨_, List.getElem?_eq_getElem hlt⟩
  unfold eval.query.world.World.try_global_children
  refine spec_bind (world_room_spec A.known.core) ?_
  intro r0 hr0
  cases r0 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    subst hr0
    rfl
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine spec_bind (gv_instance_definition hI) ?_
  intro sd hsd
  refine spec_bind (site_sizes_spec hS hrep A hI hsd.1 hu hm) ?_
  rintro ⟨r, W1, heap1, mine1, ⟨⟩⟩ hr
  simp only [uncurry]
  cases r with
  | Err h => simp only [bind_ok, from_halt, spec_ok]; exact hr.err
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps1, n1, M1, K1, hm1⟩ := hr
  dsimp only at M1 K1 hm1
  have A1 := A.next M1 K1
  simp only [Lemma.Link.QueryTable.direct_new_ids,Std.bind_assoc,uncurry,bind_ok,
    eval.query.astep.lists.allocated]
  refine spec_bind idSet_new_spec ?_
  intro s0 hs0
  refine spec_bind (global_apps_spec hS hrep A1 hnl hi (s := { «instance» := i, reads := s0 })
    (heapExtends_instance M1.step.heap hI) (PlacesOf.empty hs0) hsd.1 hL) ?_
  rintro ⟨r, W2, heap2, out, ⟨⟩⟩ hr
  simp only [uncurry]
  cases r with
  | Err h => simp only [bind_ok, from_halt, spec_ok]; exact hr.err.after M1
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps2, n2, M2, K2, hk2, hl2⟩ := hr
  dsimp only at M2 K2 hk2 hl2
  have A2 := A1.next M2 K2
  have M12 := M1.trans M2
  refine spec_bind (global_member_rows_spec hS hrep A2 hnl hi
    (heapExtends_instance M12.step.heap hI) hsd.1 hD hL (hm1.mono M2.step.places)) ?_
  rintro ⟨r, W3, heap3, mine3, ⟨⟩⟩ hr
  simp only [uncurry]
  cases r with
  | Err h => simp only [bind_ok, from_halt, spec_ok]; exact hr.err.after M12
  | Ok t =>
  simp only [bind_ok]
  obtain ⟨ps3, n3, M3, K3, hm3, hk3, hl3⟩ := hr
  dsimp only at M3 K3 hm3 hk3 hl3
  have hdv : (alloc.vec.Vec.deref t).val = t.val := by simp [alloc.vec.Vec.deref]
  simp only [Lemma.Size.direct_push_reached,Std.bind_assoc,uncurry,bind_ok]
  refine spec_bind (push_reached_spec out (alloc.vec.Vec.deref t)
    (by rw [hdv]; exact kids_reads hk3) K3.core.placesRoom (by rw [hdv]; omega)) ?_
  rintro out2 ⟨ys, ho2, hys⟩
  rw [hdv] at hys
  rw [spec_ok]
  have hpath := hi.path_eq
  subst hpath
  refine ⟨ps3, _, M12.trans M3, K3, hm3.congr fun σ => ?_, ?_, ?_⟩
  · simp only [false_or]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨lab, f, D', m, h1, h2, h3, h4, h5, h6⟩
      rw [show (c.widening c.ann).ctx.prog.definitions[I.definition]? = some D from hD] at h3
      cases h3
      exact ⟨lab, ⟨f, h1, h2⟩, m, h4, h5, h6⟩
    · rintro ⟨lab, ⟨f, h1, h2⟩, m, h4, h5, h6⟩
      exact ⟨lab, f, D, m, h1, h2, hD, h4, h5, h6⟩
  · dsimp only
    rw [ho2]
    refine kids_congr (kids_append (kids_mono M3.step.heap M3.step.places hk2) hk3 hys)
      fun J ρ => or_congr ?_ ?_
    · exact ⟨fun ⟨n, f, h1, h2, h3⟩ => ⟨n, ⟨f, h1, h2⟩, h3⟩,
        fun ⟨n, ⟨f, h1, h2⟩, h3⟩ => ⟨n, f, h1, h2, h3⟩⟩
    · exact ⟨fun ⟨n, f, h1, h2, h3⟩ => ⟨n, ⟨f, h1, h2⟩, h3⟩,
        fun ⟨n, ⟨f, h1, h2⟩, h3⟩ => ⟨n, f, h1, h2, h3⟩⟩
  · have := hys.length_eq
    rw [ho2, List.length_append]
    omega

end Lemma.Link.Globals
