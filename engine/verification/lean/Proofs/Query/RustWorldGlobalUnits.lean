module
public import Proofs.Query.RustWorldGlobalLeads
public import Proofs.Sites.U14UnitVectors
public import Proofs.QueryClosureWalk
public import Proofs.Query.RustHnfMember
public import Proofs.Steps.GivenContext
public import Proofs.Sites.U6SiteEdgesLoops

/-! `graph::nameable_units`, the units that an amount of the shape of a member
may name (`Hnf.nameableUnits`), when the dimension of the member is in the integer span of the
dimensions of their measures (`NUGate`, decided by `member`), and none otherwise, or it stops for
the indices when the integers of `member` have no room. With units, an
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

open plan.occurrences.Direct.Insts

theorem unit_vectors_direct {ctx : eval.context.Ctx} {d l : Usize}
    {dim : Slice (Usize × I64)} {out : eval.query.graph.UnitVectors}
    (call : eval.query.graph.unit_vectors ctx d l dim = ok out) :
    eval.query.graph.try_unit_vectors Lemma_irEvalQueryGraphUnitBuffer ctx d l dim () =
      ok (.Ok out,()) := by
  unfold eval.query.graph.unit_vectors at call
  obtain ⟨⟨r,⟨⟩⟩,run,last⟩ := (HeapSpec.bind_eq_ok ..).mp call
  cases r with
  | Err _ => simp at last
  | Ok u =>
    have eq : u = out := by simpa using last
    exact eq ▸ run

open Classical in
/-- **`nameable_units`**: the units of `Hnf.nameableUnits` when `NUGate`, else none, or it stops
for the indices. -/
theorem try_nameable_units_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (V : VEnv ctx P A) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m) :
    eval.query.graph.try_nameable_units Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _) ctx d l () ⦃ r => IndexOr (fun u =>
      u.val.map vals3 = if NUGate P A d.val l.val then nameableUnits P A d.val l.val else []) r.1 ⦄ := by
  obtain ⟨D, mm, hD, hmm⟩ := hm
  unfold eval.query.graph.try_nameable_units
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
    show _ = _
    simp [hn]
  | some dimv =>
    rw [hro] at hdr
    cases hdm : amountDim mm.ty with
    | none => rw [hdm] at hdr; exact hdr.elim
    | some Dm =>
      rw [hdm] at hdr
      dsimp only
      obtain ⟨u, hu, hu1, hu2, hu3⟩ := spec_imp_exists (unit_vectors_spec V d l ⟨D, mm, hD, hmm⟩
        (alloc.vec.Vec.deref dimv) (by rw [Proofs.deref_val]; exact hdr))
      simp only [unit_vectors_direct hu,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      refine spec_bind (try_member_spec (alloc.vec.Vec.deref u.vectors)
        (alloc.vec.Vec.deref u.target) (by rw [Proofs.deref_val]; exact hu2)
        (by rw [Proofs.deref_val]; exact hu3) (unitVectors_width P A d.val l.val Dm)) ?_
      rintro ⟨b | s,⟨⟩⟩ hbv
      swap
      · simp only [uncurry,bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
        exact hbv
      simp only [uncurry,bind_ok]
      have hbv : b = _ := hbv
      have hg := hng Dm hdm
      cases b with
      | true =>
        simp only [↓reduceIte, spec_ok]
        have h1 : NUGate P A d.val l.val := hg.mpr hbv.symm
        show _ = _
        simp only [h1, ↓reduceIte]
        exact hu1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        have h2 : ¬ NUGate P A d.val l.val := fun h => by rw [hg.mp h] at hbv; cases hbv
        show _ = _
        simp [h2]

open Classical in
theorem nameable_units_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (V : VEnv ctx P A) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m) :
    eval.query.graph.nameable_units ctx d l ⦃ r => IndexOr (fun u =>
      u.val.map vals3 = if NUGate P A d.val l.val then nameableUnits P A d.val l.val else []) r ⦄ := by
  obtain ⟨⟨r,⟨⟩⟩,call,post⟩ := spec_imp_exists (try_nameable_units_spec V d l hm)
  simpa [eval.query.graph.nameable_units,call,uncurry,bind_ok,spec_ok] using post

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

/-- An amount of the dimension `dim` that has the shape of the member has `dim` in the integer span
of the dimensions of the measures of the units it may name (decided by `member`): the part of
`nameable_iff` without the key of a row. -/
theorem member_of_spannable (c : Ctx) (d l : Nat) (dim : Dimension) (ms axes : List Nat)
    (hms : ∀ m, m ∈ ms ↔ ∃ p u, Nameable c d l p m u)
    (h : Closure.Spannable c d l dim) :
    member (ms.map fun m => axes.map fun i => c.prog.dim m i) (axes.map fun i => dim i) =
      true := by
  rw [member_iff_width _ _ axes.length (by simp), range_get_eq_rowSet, vec_axes]
  have hrow : ∀ m ∈ ms, dense axes (c.prog.dim m) ∈
      rowSet axes.length (ms.map fun m => axes.map fun i => c.prog.dim m i) := by
    intro m hm
    exact ⟨_, List.mem_map_of_mem hm, vec_axes axes _⟩
  obtain ⟨n, fs, hsh⟩ := h
  cases hsh with
  | amount _ hf hu hd =>
    rw [← hd, Program.factorsDim]
    clear hd hf
    induction fs with
    | nil => simp
    | cons f fs ih =>
      rw [List.map_cons, List.sum_cons, map_add, map_smul]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
        (ih fun g hg => hu g (by simp [hg]))
      obtain ⟨dd, e, h1, h2, h3⟩ := hu f (by simp)
      exact hrow _ ((hms _).2 ⟨_, _, dd, e, h1, h2, h3⟩)

/-- **An amount of the shape of the member exists only when `nameable_units` gives its units**
(`NUGate`). -/
theorem nugate_of_gate (c : Ctx) (d l : Nat) (h : Closure.Gate c d l) :
    NUGate c.prog c.ann d l := by
  obtain ⟨D, m, dim, hD, hm, hdim, hsp⟩ := h
  exact ⟨D, m, dim, hD, hm, hdim, member_of_spannable c d l dim _ _ (mem_unitMeasures c d l) hsp⟩

open Classical in
/-- A unit of `nameable_units` is a unit of a table of a definition of the program, with a size. -/
theorem mem_nameableUnits_def {P : Program} {A : Annotations} {d l : Nat} {x : Nat × Nat × Nat}
    (h : x ∈ nameableUnits P A d l) :
    ∃ D, P.definitions[x.1]? = some D ∧ (∃ t ∈ D.tables, x.2.1 = t.measure ∧
      ∃ r ∈ t.rows, x.2.2 = r.name) ∧ ((P.definitions[x.1]?).bind (·.size x.2.1 x.2.2)).isSome := by
  unfold nameableUnits at h
  rw [List.mem_eraseDups, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨hm, hn, -⟩ := h
  obtain ⟨dd, -, hdd⟩ := List.mem_flatMap.mp hm
  split_ifs at hdd
  · unfold tableUnits at hdd
    cases hD : P.definitions[dd]? with
    | none => rw [hD] at hdd; simp at hdd
    | some D =>
      rw [hD] at hdd
      obtain ⟨t, ht, hr0⟩ := List.mem_flatMap.mp hdd
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr0
      exact ⟨D, hD, ⟨t, ht, rfl, r, hr, rfl⟩, by simpa [hD] using hn⟩
  · simp at hdd

open Classical in
/-- The definition of a unit of `nameable_units` is a definition of the program. -/
theorem units_def_lt {P : Program} {A : Annotations} {d l : Nat}
    {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 = if NUGate P A d l then nameableUnits P A d l else []) :
    ∀ x ∈ units, x.1.val < P.definitions.length := by
  intro x hx
  have hxm : vals3 x ∈ units.map vals3 := List.mem_map_of_mem hx
  rw [hu] at hxm
  split_ifs at hxm
  · obtain ⟨D, hD, -⟩ := mem_nameableUnits_def hxm
    exact (List.getElem?_eq_some_iff.mp hD).1
  · simp at hxm

end Lemma.Link.QueryWorld
