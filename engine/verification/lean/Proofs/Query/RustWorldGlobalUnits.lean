module
public import Proofs.Query.RustWorldGlobalLeads
public import Proofs.Room.U14UnitSpan
public import Proofs.Steps.GivenContext
public import Proofs.Room.U6SiteEdgesLoops

/-! Part C9d of goal 5: `graph::nameable_units`, the units that an amount of the shape of a member
may name (`Hnf.nameableUnits`), when the dimension of the member is in the integer span of the
dimensions of their measures (`NUGate`, decided by `member`), and none otherwise. With units, an
amount of the shape exists (`Closure.Gate`, `gate_of_units`), and the definitions of the units are
the definitions of `Closure.OpenUnits` (`openUnits_iff`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Hnf Lemma.Link.RoomUnit Lemma.Link.QueryHnf

/-- `nameable_units` gives units: the member holds amounts, and its dimension is in the integer
span of the dimensions of the measures of the units its shape may name. -/
def NUGate (P : Program) (A : Annotations) (d l : Nat) : Prop :=
  ∃ D m dim, P.definitions[d]? = some D ∧ D.member l = some m ∧ amountDim m.ty = some dim ∧
    member (unitVectors P A d l dim) (unitTarget P A d l dim) = true

/-- The non-amount skip and the two outcomes of the integer span test.
The false branch still carries the complete input of the HNF computation. -/
def NameRun (ctx : eval.context.Ctx) (P : Program) (A : Annotations) (d l : Usize)
    (out : alloc.vec.Vec (Usize × Usize × Usize))
    (storage : Slice (Usize × I64) → eval.query.graph.UnitVectors → Prop) : Prop :=
  ∃ D m rm, P.definitions[d.val]? = some D ∧ D.member l.val = some m ∧
    ctx.member d l = ok (some rm) ∧ MemberRep ctx.program.exprs.nodes.val rm m ∧
    ((eval.query.graph.amount_dimension rm.ty = ok none ∧ amountDim m.ty = none ∧
      out = alloc.vec.Vec.new _) ∨
    ∃ dimv dim u b,
      eval.query.graph.amount_dimension rm.ty = ok (some dimv) ∧ amountDim m.ty = some dim ∧
      DimRep dimv dim ∧ eval.query.graph.unit_vectors ctx d l dimv.deref = ok u ∧
      VectorRun ctx P A d l dimv.deref u ∧ storage dimv.deref u ∧
      u.units.val.map vals3 = nameableUnits P A d.val l.val ∧
      QueryHnf.RowsRep u.vectors.val (unitVectors P A d.val l.val dim) ∧
      QueryHnf.RowRep u.target.val (unitTarget P A d.val l.val dim) ∧
      MemberRoom (unitVectors P A d.val l.val dim) (unitTarget P A d.val l.val dim) ∧
      eval.query.hnf.member u.vectors.deref u.target.deref = ok b ∧
      b = member (unitVectors P A d.val l.val dim) (unitTarget P A d.val l.val dim) ∧
      out = if b then u.units else alloc.vec.Vec.new _)

open Classical in
/-- **`nameable_units`**: the units of `Hnf.nameableUnits` when `NUGate`, else none. The room of
`member` is the planner's (`Program.HnfRoom`). -/
theorem nameable_units_run {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (V : VEnv ctx P A) (hH : P.HnfRoom A) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m) :
    ∀ storage : Slice (Usize × I64) → eval.query.graph.UnitVectors → Prop,
    (∀ (dim : Slice (Usize × I64)) (u : eval.query.graph.UnitVectors) D, DimListRep dim.val D →
      u.units.val.map vals3 = nameableUnits P A d.val l.val →
      VectorRun ctx P A d l dim u → storage dim u) →
    eval.query.graph.nameable_units ctx d l ⦃ u =>
      u.val.map vals3 = (if NUGate P A d.val l.val then nameableUnits P A d.val l.val else []) ∧
      NameRun ctx P A d l u storage ⦄ := by
  intro storage pay
  obtain ⟨D, mm, hD, hmm⟩ := hm
  unfold eval.query.graph.nameable_units
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (given_member V.prog V.tables d l)
  rw [ho, bind_ok]
  rw [hD] at hov
  dsimp only at hov
  rw [hmm] at hov
  obtain ⟨rm, rfl, hmrep⟩ := hov
  dsimp only
  rw [amount_dimension_eq, bind_ok]
  have hdr := amount_dimension_rep hmrep.2.1
  have hng : ∀ dim, amountDim mm.ty = some dim →
      (NUGate P A d.val l.val ↔ member (unitVectors P A d.val l.val dim)
        (unitTarget P A d.val l.val dim) = true) := by
    intro dim hdm
    constructor
    · rintro ⟨D', m', dim', hD', hm', hdm', hb⟩
      rw [hD] at hD'
      obtain rfl := Option.some.inj hD'
      rw [hmm] at hm'
      obtain rfl := Option.some.inj hm'
      rw [hdm] at hdm'
      obtain rfl := Option.some.inj hdm'
      exact hb
    · intro hb
      exact ⟨D, mm, dim, hD, hmm, hdm, hb⟩
  cases hro : rTyDim rm.ty with
  | none =>
    rw [hro] at hdr
    simp only [spec_ok]
    have hn : ¬ NUGate P A d.val l.val := by
      rintro ⟨D', m', dim, hD', hm', hdm, -⟩
      rw [hD] at hD'
      obtain rfl := Option.some.inj hD'
      rw [hmm] at hm'
      obtain rfl := Option.some.inj hm'
      unfold DimOptRep at hdr
      rw [hdm] at hdr
      exact hdr
    refine ⟨by simp [hn],D,mm,rm,hD,hmm,ho,hmrep,.inl ⟨by rw [amount_dimension_eq,hro],?_,rfl⟩⟩
    cases hdm : amountDim mm.ty with
    | none => rfl
    | some dim => rw [hdm] at hdr; exact hdr.elim
  | some dimv =>
    rw [hro] at hdr
    cases hdm : amountDim mm.ty with
    | none => rw [hdm] at hdr; exact hdr.elim
    | some Dm =>
      rw [hdm] at hdr
      dsimp only
      obtain ⟨u, hu, hu1, hu2, hu3, run⟩ := spec_imp_exists (unit_vectors_run V d l ⟨D, mm, hD, hmm⟩
        (alloc.vec.Vec.deref dimv) (by rw [Proofs.deref_val]; exact hdr))
      rw [hu, bind_ok]
      obtain ⟨b, hb, hbv⟩ := spec_imp_exists (member_spec (alloc.vec.Vec.deref u.vectors)
        (alloc.vec.Vec.deref u.target) (by rw [Proofs.deref_val]; exact hu2)
        (by rw [Proofs.deref_val]; exact hu3) (unitVectors_width P A d.val l.val Dm)
        (hH d.val l.val D mm Dm hD hmm hdm))
      rw [hb, bind_ok]
      have hg := hng Dm hdm
      have paid := pay _ u Dm (by rw [deref_val]; exact hdr) hu1 run
      have actual : NameRun ctx P A d l (if b then u.units else alloc.vec.Vec.new _) storage :=
        ⟨D,mm,rm,hD,hmm,ho,hmrep,.inr ⟨dimv,Dm,u,b,by rw [amount_dimension_eq,hro],hdm,hdr,
          hu,run,paid,hu1,hu2,hu3,hH d.val l.val D mm Dm hD hmm hdm,hb,hbv,rfl⟩⟩
      cases b with
      | true =>
        simp only [↓reduceIte, spec_ok]
        have h1 : NUGate P A d.val l.val := hg.mpr hbv.symm
        simp only [h1, ↓reduceIte]
        exact ⟨hu1,actual⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        have h2 : ¬ NUGate P A d.val l.val := fun h => by rw [hg.mp h] at hbv; cases hbv
        simp only [h2, ↓reduceIte]
        exact ⟨rfl,actual⟩

open Classical in
theorem nameable_units_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (V : VEnv ctx P A) (hH : P.HnfRoom A) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m) :
    eval.query.graph.nameable_units ctx d l ⦃ u =>
      u.val.map vals3 = if NUGate P A d.val l.val then nameableUnits P A d.val l.val else [] ⦄ := by
  exact spec_mono (nameable_units_run V hH d l hm (fun _ _ => True)
    (fun _ _ _ _ _ _ => trivial)) fun _ h => h.1

/-! ## The gate and the definitions of the units -/

/-- An amount of the dimension `dim` has the shape of the member when `dim` is in the integer span
of the dimensions of the measures of the units it may name (decided by `member`) and some unit may
be named: the part of `nameable_iff` without the key of a row. -/
theorem spannable_of_member (c : Ctx) (d l : Nat) (dim : Dimension) (ms axes : List Nat)
    (hms : ∀ m, m ∈ ms ↔ ∃ p u, Nameable c d l p m u)
    (hax : ∀ i, (dim i ≠ 0 ∨ ∃ m ∈ ms, c.prog.dim m i ≠ 0) → i ∈ axes)
    (hmem : member (ms.map fun m => axes.map fun i => c.prog.dim m i) (axes.map fun i => dim i) =
      true)
    {p0 : Key} {m0 u0 : Nat} (hn0 : Nameable c d l p0 m0 u0) :
    Closure.Spannable c d l dim := by
  rw [member_iff_width _ _ axes.length (by simp), range_get_eq_rowSet, vec_axes] at hmem
  rw [← range_get_eq_rowSet, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨cf, hcf⟩ := hmem
  have hlen : (ms.map fun m => axes.map fun i => c.prog.dim m i).length = ms.length := by simp
  let mOf : Fin (ms.map fun m => axes.map fun i => c.prog.dim m i).length → Nat :=
    fun i => ms[i.val]'(hlen ▸ i.isLt)
  have hmOf : ∀ i, mOf i ∈ ms := fun i => List.getElem_mem _
  choose pOf uOf hOf using fun i => (hms (mOf i)).1 (hmOf i)
  let w : Dimension := ∑ i, cf i • c.prog.dim (mOf i)
  have hw : w = dim := by
    have hdw : dense axes w = dense axes dim := by
      rw [← hcf, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← vec_axes]
      congr 2
      simp [mOf]
    ext j'
    by_cases hj : j' ∈ axes
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
      exact congrFun hdw ⟨k, hk⟩
    · have hd0 : dim j' = 0 := by
        by_contra hne
        exact hj (hax _ (Or.inl hne))
      rw [hd0]
      simp only [w]
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finsupp.smul_apply, smul_eq_mul]
      have h0 : c.prog.dim (mOf i) j' = 0 := by
        by_contra hne
        exact hj (hax _ (Or.inr ⟨_, hmOf i, hne⟩))
      rw [h0, mul_zero]
  let fs : List (Key × Nat × Nat × Int) :=
    List.ofFn (fun i => (pOf i, mOf i, uOf i, cf i)) ++ [(p0, m0, u0, 0)]
  refine ⟨1, fs, Shape.amount fits_one (by simp [fs]) ?_ ?_⟩
  · intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
      exact hOf i
    · rw [List.mem_singleton.1 hf]
      exact hn0
  · rw [Program.factorsDim, ← hw]
    simp only [fs, List.map_append, List.map_ofFn, List.sum_append, List.sum_ofFn, w,
      Function.comp_def, List.map_singleton, List.sum_singleton, zero_smul, add_zero]

/-- A unit of `nameableUnits` is one that an amount of the shape of the member may name, at the
key of some site of its definition, and back. -/
theorem mem_nameableUnits (c : Ctx) (d l : Nat) (x : Nat × Nat × Nat) :
    x ∈ nameableUnits c.prog c.ann d l ↔
      ∃ p, Nameable c d l p x.2.1 x.2.2 ∧ c.evidence.site p = some x.1 := by
  obtain ⟨dd, m, u⟩ := x
  simp only [nameableUnits, List.mem_eraseDups, List.mem_filter, List.mem_flatMap, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨dd', hdd, hin⟩, hun, hrank⟩
    by_cases hs : SiteDef c.prog c.ann dd'
    · rw [ite_eq_left hs] at hin
      unfold tableUnits at hin
      split at hin
      · simp only [List.mem_flatMap, List.mem_map] at hin
        obtain ⟨t, -, r, -, he⟩ := hin
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -, -⟩ := he
        obtain ⟨p, hp⟩ := hs
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hun
        exact ⟨p, ⟨dd', e, hp, he, hrank⟩, hp⟩
      · simp at hin
    · rw [ite_eq_right hs] at hin
      simp at hin
  · rintro ⟨p, ⟨dd', e, hp, he, hrank⟩, hp'⟩
    rw [hp] at hp'
    obtain rfl := Option.some.inj hp'
    obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨t, ht, hrow⟩ := Option.bind_eq_some_iff.mp hsz
    obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp hrow
    have htm := List.find?_some ht
    have hrn := List.find?_some hr
    simp only [decide_eq_true_eq] at htm hrn
    refine ⟨⟨dd', (List.getElem?_eq_some_iff.mp hD).1, ?_⟩, ?_, hrank⟩
    · rw [ite_eq_left ⟨p, hp⟩]
      unfold tableUnits
      rw [hD]
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨t, List.mem_of_find?_eq_some ht, r, List.mem_of_find?_eq_some hr, by rw [htm, hrn]⟩
    · exact Option.isSome_iff_exists.mpr ⟨e, he⟩

/-- **The definitions of the units of `nameableUnits` are those of `Closure.OpenUnits`.** -/
theorem openUnits_iff (c : Ctx) (d l dd : Nat) :
    Closure.OpenUnits c d l dd ↔ ∃ x ∈ nameableUnits c.prog c.ann d l, x.1 = dd := by
  constructor
  · rintro ⟨p, mm, u, hn, hs⟩
    exact ⟨(dd, mm, u), (mem_nameableUnits c d l _).mpr ⟨p, hn, hs⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hn, hs⟩ := (mem_nameableUnits c d l x).mp hx
    exact ⟨p, x.2.1, x.2.2, hn, hs⟩

/-- **With units, an amount of the shape of the member exists** (`Closure.Gate`). -/
theorem gate_of_units (c : Ctx) (d l : Nat) (hg : NUGate c.prog c.ann d l)
    (hne : nameableUnits c.prog c.ann d l ≠ []) : Closure.Gate c d l := by
  obtain ⟨D, m, dim, hD, hm, hdim, hb⟩ := hg
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨p, hn, -⟩ := (mem_nameableUnits c d l x).mp hx
  exact ⟨D, m, dim, hD, hm, hdim, spannable_of_member c d l dim _ _ (mem_unitMeasures c d l)
    (unitAxes_cover c.prog c.ann d l dim) hb hn⟩

/-! ## The marks of `leads_to_units` are `Closure.Leads` -/

/-- **The edges of `site_edges` lead where the site edges lead**: from a definition, a definition
of `U` is reached along the edges exactly when it is reached along `Closure.SiteEdge`. -/
theorem leadsE_iff (c : Ctx) {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk c.prog c.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge c.prog c.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {U U' : Nat → Prop} (hU : ∀ d, U' d ↔ U d) (d : Nat) :
    LeadsE edges U' d ↔ Closure.Leads c U d := by
  constructor
  · intro h
    induction h with
    | here hu => exact .here ((hU _).mp hu)
    | edge he _ ih =>
      obtain ⟨v, hv, x, hx, rfl⟩ := he
      rcases hok _ v hv x hx with ⟨nm, h1, l, args, h2⟩ | ⟨lab, D, m, h1, hD, hm, hg, ht⟩
      · exact .edge (s := .application nm.val) (Or.inl ⟨nm.val, l, args, rfl, h2⟩) ih
      · exact .edge (s := .label lab.val) (Or.inr ⟨lab.val, D, m, rfl, hD, hm, hg, ht⟩) ih
  · intro h
    induction h with
    | here hu => exact .here ((hU _).mpr hu)
    | @edge d0 f0 s0 he _ ih =>
      refine .edge ?_ ih
      have hse : Hnf.SiteEdge c.prog c.ann d0 f0 := by
        rcases he with ⟨n, l, args, -, h⟩ | ⟨l, D, m, -, hD, hm, hg, ht⟩
        · exact Or.inl ⟨n, l, args, h⟩
        · exact Or.inr ⟨D, l, m, hD, hm, hg, ht⟩
      exact hall _ _ hse

/-- **The marks of `leads_to_units` on the units of `nameable_units` are `Closure.Leads` of
`Closure.OpenUnits`**, when the member has units. -/
theorem leads_open (c : Ctx) {d l : Nat} {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk c.prog c.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge c.prog c.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 = nameableUnits c.prog c.ann d l) (f : Nat) :
    LeadsE edges (UnitDef units) f ↔ Closure.Leads c (Closure.OpenUnits c d l) f := by
  refine leadsE_iff c hok hall (fun dd => ?_) f
  rw [openUnits_iff, ← hu]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨vals3 x, List.mem_map_of_mem hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hx, rfl⟩

open Classical in
/-- **The premise `hnamed` of `canonical_child_spec` from the marks of the Rust**: with the units
of `nameable_units` not empty, a key at a site of a definition that `leads_to_units` marks is on
the way to a unit that a value of the shape of the member names. -/
theorem named_of_lead {w : World} {d l : Nat}
    {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units ≠ []) {leads : List Bool}
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    {f : Nat} (hf : leads[f]? = some true) {κ q : Key} (hm : Key.Matches κ q)
    (hs : w.ctx.evidence.site q = some f) :
    ∃ fu, NamedUnit w d l fu ∧ Demand.ToUnit fu.1 κ := by
  by_cases hg : NUGate w.ctx.prog w.ctx.ann d l
  · simp only [hg, ↓reduceIte] at hu
    have hne' : nameableUnits w.ctx.prog w.ctx.ann d l ≠ [] := by
      rw [← hu]; simpa using hne
    have hL := (leads_open w.ctx hok hall hu f).mp ((hleads f true hf).mp rfl)
    exact named_of_leads (gate_of_units w.ctx d l hg hne') hm hs hL
  · simp only [hg, ↓reduceIte] at hu
    exact absurd (List.map_eq_nil_iff.mp hu) hne

end Lemma.Link.QueryWorld
