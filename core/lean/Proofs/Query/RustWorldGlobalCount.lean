module
public import Proofs.Query.RustWorldGlobalEnd
public import Proofs.Query.RustWorldGlobalUnits
public import Proofs.Room.U7Tables
public import Proofs.Room.U9SiteDefs

/-! Part C9d of goal 5: the quantities of `global_reads_of` that are of the program, not of the
world of the Rust. The table of applications of any context whose tables agree with the program
(`ApplicationsRep`) has at most `2^60` entries (each entry is a pair of a definition and a node
its roots reach, at most `2^28` per root by `SearchOk`, and the roots are at most the nodes of the
annotations at their spots, `Annotations.Representable`); so the room of `site_edges` holds. The
units of `nameable_units` are at most the units of the tables of the program (`allUnits`). The
growth of the walk (`walkF`) grows with these counts, and the facts `global_walk` and
`leads_to_units` take of the units and the edges hold. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf

/-! ## The entries of the table of applications -/

/-- The name of the application at the node `e` (`0` at another node). -/
def appNameOf (nodes : List ir.program.Node) (e : Nat) : Nat :=
  match nodes[e]? with
  | some (.Apply _ n _) => n.val
  | _ => 0

/-- The roots of the definition `d` (none past the definitions). -/
def rootsAt (rp : ir.program.Program) (d : Nat) : List (Option Usize × Usize) :=
  ((rp.definitions.val[d]?).map defRoots).getD []

/-- The pairs of a definition and a node that its roots reach. -/
noncomputable def reachPairs (rp : ir.program.Program) : List (Nat × Nat) :=
  (List.range rp.definitions.val.length).flatMap fun d =>
    ((List.range rp.exprs.nodes.val.length).filter fun e =>
      decide (Reached rp.exprs.nodes.val (rootsAt rp d) e)).map fun e => (d, e)

theorem length_filter_sum {α : Type} (l : List α) (p : α → Prop) :
    (l.filter fun e => decide (p e)).length = (l.map fun e => if p e then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp [h, ih]
      omega
    · simp [h, ih]

/-- The keys of an entry of the table of applications are found. -/
theorem keyGet_of_mem {t : eval.table.KeyTable} {e : eval.table.KeyEntry} (he : e ∈ t.entries.val) :
    ∃ k, keyGet t e.key.1.val e.key.2.1.val e.key.2.2.val = some k := by
  unfold keyGet
  have hs : (t.entries.val.find? fun x => x.key.1.val == e.key.1.val &&
      x.key.2.1.val == e.key.2.1.val && x.key.2.2.val == e.key.2.2.val).isSome := by
    rw [List.find?_isSome]
    exact ⟨e, he, by simp⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨x.value.val, by rw [hx]; rfl⟩

/-- **The entries of a table of applications that agrees with the program are at most the pairs
of a definition and a node its roots reach**: an entry `(d, n)` has the application of the name
`n` that a root of `d` reaches (`ApplicationsRep`), and no two entries have one key. -/
theorem app_entries_le (rp : ir.program.Program) (t : eval.context.Tables)
    (h : ApplicationsRep rp t) : t.application_of.entries.val.length ≤ (reachPairs rp).length := by
  set es := t.application_of.entries.val
  have hc0 : ∀ e ∈ es, e.key.2.2.val = 0 := by
    intro e he
    obtain ⟨k, hk⟩ := keyGet_of_mem he
    have := h.2 e.key.1.val e.key.2.1.val e.key.2.2.val
    rw [hk] at this
    exact this.1
  let f : eval.table.KeyEntry → Nat × Nat := fun e => (e.key.1.val, e.key.2.1.val)
  have hmap : es.map (fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) =
      (es.map f).map (fun p => (p.1, p.2, 0)) := by
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp [f, hc0 e he]
  have hnd : (es.map f).Nodup := by
    have := h.1.1
    rw [hmap] at this
    exact this.of_map _
  have hsub : es.map f ⊆ (reachPairs rp).map fun q => (q.1, appNameOf rp.exprs.nodes.val q.2) := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨k, hk⟩ := keyGet_of_mem he
    have := h.2 e.key.1.val e.key.2.1.val e.key.2.2.val
    rw [hk] at this
    obtain ⟨-, D, a, i, r, hD, -, hr, -, ⟨hreach, fn, n', args, hnode, hn'⟩, -, -⟩ := this
    refine List.mem_map.mpr ⟨(e.key.1.val, a.expr.val), ?_, ?_⟩
    · have hd : e.key.1.val < rp.definitions.val.length := (List.getElem?_eq_some_iff.mp hD).1
      have he' : a.expr.val < rp.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hnode).1
      have hroots : rootsAt rp e.key.1.val = defRoots D := by simp [rootsAt, hD]
      simp only [reachPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        decide_eq_true_eq, Prod.mk.injEq]
      exact ⟨e.key.1.val, hd, a.expr.val, ⟨he', by
        rw [hroots]; exact ⟨r, List.mem_of_getElem? hr, hreach⟩⟩, rfl, rfl⟩
    · simp [f, appNameOf, hnode, hn']
  have := (List.subperm_of_subset hnd hsub).length_le
  simpa using this

/-- The pairs reached are at most `2^28` for each root (`SearchOk`). -/
theorem reachPairs_le {rp : ir.program.Program} (hok : SearchOk rp) :
    (reachPairs rp).length ≤ 2 ^ 28 * (rp.definitions.val.map fun D => (defRoots D).length).sum := by
  unfold reachPairs
  rw [List.length_flatMap]
  have h1 : ∀ d ∈ List.range rp.definitions.val.length,
      (((List.range rp.exprs.nodes.val.length).filter fun e =>
        decide (Reached rp.exprs.nodes.val (rootsAt rp d) e)).map fun e => (d, e)).length ≤
      2 ^ 28 * (((rp.definitions.val[d]?).map fun D => (defRoots D).length).getD 0) := by
    intro d hd
    have hdl : d < rp.definitions.val.length := List.mem_range.mp hd
    rw [List.length_map, length_filter_sum]
    have hr : rootsAt rp d = defRoots rp.definitions.val[d] := by
      simp [rootsAt, List.getElem?_eq_getElem hdl]
    rw [hr, List.getElem?_eq_getElem hdl]
    exact reachedCount_le_roots hok (List.getElem_mem hdl)
  have h2 := List.sum_le_sum h1
  rw [List.sum_map_mul_left, sum_map_range_getD] at h2
  simpa using h2

/-- **The table of applications of a context of a plan has fewer than `2^60` entries.** -/
theorem app_entries_lt {rp : ir.program.Program} {t : eval.context.Tables} {P : Program}
    {A : Annotations} (hprog : ProgramRep rp P) (hw : WfExprs rp.exprs.nodes.val)
    (hP : P.Representable) (hA : Annotations.Representable P A) (h : ApplicationsRep rp t) :
    t.application_of.entries.val.length < 2 ^ 60 := by
  have hok := Encode.searchOk_of hprog hw hP A
  have h1 := app_entries_le rp t h
  have h2 := reachPairs_le hok
  have h3 := roots_le_spotNodes hprog A
  have h4 := hA.2.1
  unfold nameLimit at h4
  have : 2 ^ 28 * (rp.definitions.val.map fun D => (defRoots D).length).sum ≤
      2 ^ 28 * 4294967295 := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **The room of `site_edges` and what `nameable_units` needs** (`VEnv`), for the context of a
world of the model: the entries of its table of applications are fewer than `2^60`
(`app_entries_lt`) and the members of the program are at most the nodes of the annotations at their
spots (`memBefore_le_spotNodes`), both below `nameLimit`-sized bounds. -/
theorem vEnv_of_w {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {w : World} (hc : WCtx nodes ctx w) (hh : WHeap nodes ctx heap w)
    (hA : Annotations.Representable w.ctx.prog w.ctx.ann) : VEnv ctx w.ctx.prog w.ctx.ann := by
  have hn := app_entries_lt hc.agree.prog hh.wfProg.1 hc.repr hA hc.agree.tables.2.2.2.2.1
  have hm := memBefore_le_spotNodes w.ctx.prog w.ctx.ann
  have hs := hA.2.1
  have hmax := room_usize_max hc.repr.1
  unfold nameLimit at hs
  exact ⟨hc.agree.prog, hc.repr, hh.ann, hh.wfAnn, hc.agree.tables,
    appAgree_of ctx hc.agree.prog hh.wfProg.1 hc.agree.tables, by omega⟩

/-- The entries of the table of applications of the context of a world of the model are fewer than
`2^60`. -/
theorem app_entries_lt_w {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {w : World} (hc : WCtx nodes ctx w) (hh : WHeap nodes ctx heap w)
    (hA : Annotations.Representable w.ctx.prog w.ctx.ann) :
    ctx.tables.application_of.entries.val.length < 2 ^ 60 :=
  app_entries_lt hc.agree.prog hh.wfProg.1 hc.repr hA hc.agree.tables.2.2.2.2.1

/-! ## The units of `nameable_units` -/

theorem eraseDups_length_le {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.length ≤ l.length := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.length_cons]
      have hf : (l.filter fun b => !b == a).length ≤ l.length := List.length_filter_le _ _
      have := ih _ (by simp at h; omega) (l.filter fun b => !b == a) rfl
      simp at h
      omega

/-- The units of the tables of the program, by definition. -/
noncomputable def allUnits (P : Program) : Nat :=
  ((List.range P.definitions.length).flatMap (tableUnits P)).length

theorem nameableUnits_length_le (P : Program) (A : Annotations) (d l : Nat) :
    (nameableUnits P A d l).length ≤ allUnits P := by
  unfold nameableUnits allUnits
  refine (eraseDups_length_le _).trans ((List.length_filter_le _ _).trans ?_)
  rw [List.length_flatMap, List.length_flatMap]
  apply List.sum_le_sum
  intro dd _
  split_ifs <;> simp

/-- **The units of `nameable_units` are at most the units of the program.** -/
theorem units_length_le {P : Program} {A : Annotations} {d l : Nat}
    {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 = if NUGate P A d l then nameableUnits P A d l else []) :
    units.length ≤ allUnits P := by
  have h := congrArg List.length hu
  rw [List.length_map] at h
  rw [h]
  split_ifs
  · exact nameableUnits_length_le P A d l
  · simp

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

/-- **The units of `nameable_units` are `UnitsOk`**: their measures and names are below
`nameLimit` (`Program.Named`), and the program has the node of their size
(`sizeNodes_of_program`). -/
theorem unitsOk_of {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World}
    (hc : WCtx nodes ctx w) {d l : Nat} {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (sd : Usize) : UnitsOk nodes sd units := by
  intro x hx _
  have hxm : vals3 x ∈ units.map vals3 := List.mem_map_of_mem hx
  rw [hu] at hxm
  split_ifs at hxm
  · obtain ⟨D, hD, ⟨t, ht, hm, r, hr, hn⟩, hs⟩ := mem_nameableUnits_def hxm
    have hN := hc.repr.2.1.2.2.1 D (List.mem_of_getElem? hD)
    have hT := hN.2.2 t ht
    simp only [vals3] at hD hm hn hs
    refine ⟨by rw [hm]; exact hT.1, by rw [hn]; exact hT.2 r hr, ?_⟩
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨D', hD', hsz⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨i, mU, uU, hi, hmU, huU⟩ :=
      sizeNodes_of_program (c := w.ctx) hc.agree.prog _ D' _ _ e hD' hsz
    exact ⟨i, hc.nodes ▸ .sizeOf hi hmU huU⟩
  · simp at hxm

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

/-! ## The edges of `site_edges` -/

/-- **The target of a site edge is a definition of the program** (`Scoped` for an application,
`Ty.WF` of the member type of `WellTyped` for a list of rows). -/
theorem siteEdge_lt {P : Program} {A : Annotations} (hsh : Shaped P A) (hsc : Scoped P A)
    (hty : WellTyped P A) {d f : Nat} (h : SiteEdge P A d f) : f < P.definitions.length := by
  rcases h with ⟨n, l, args, ha⟩ | ⟨D, l, m, hD, hm, -, ht⟩
  · exact app_target_lt hsh hsc ha
  · have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
    have hwf := ((hty.2.2 d D hD).2.1 m hmem).1
    rcases ht with ht | ht
    · rw [ht] at hwf
      exact hwf.2 _ (Finset.mem_singleton_self _)
    · rw [ht] at hwf
      exact hwf.2

/-! ## The growth of the walk in its counts -/

theorem iterate_le_of_le {f f' : Nat → Nat} (hle : ∀ x, f x ≤ f' x) (hf' : Grows f') (k n : Nat) :
    f^[k] n ≤ f'^[k] n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hle _).trans (hf'.1 ih)

theorem gcF_le_counts {g : Nat → Nat} (hg : Grows g) {E E' U U' M M' : Nat} (hE : E ≤ E')
    (hU : U ≤ U') (hM : M ≤ M') (n : Nat) : gcF g E U M n ≤ gcF g E' U' M' n := by
  unfold gcF
  have hA := grows_appF hg
  have hB := grows_memB hg
  have h1 : (appF g)^[E] (2 * n + 3 * U) ≤ (appF g)^[E'] (2 * n + 3 * U') :=
    (iterate_le_iterate hA hE _).trans (iterate_mono hA E' (by omega))
  exact (iterate_mono hB M h1).trans (iterate_le_iterate hB hM _)

/-- **`walkF` grows with the counts** of entries, units and members. -/
theorem walkF_le_counts {g : Nat → Nat} (hg : Grows g) {E E' U U' M M' : Nat} (hE : E ≤ E')
    (hU : U ≤ U') (hM : M ≤ M') (n : Nat) : walkF g E U M n ≤ walkF g E' U' M' n := by
  have hC : Grows (childF g) := grows_iterate (grows_stepF hg) 7
  have h1 := gcF_le_counts hg hE hU hM n
  have h2 : walkC g E U M n ≤ walkC g E' U' M' n := Nat.mul_le_mul (by omega) h1
  have h3 : (childF g)^[walkC g E U M n] (gcF g E U M n) ≤
      (childF g)^[walkC g E' U' M' n] (gcF g E' U' M' n) :=
    (iterate_mono hC _ h1).trans (iterate_le_iterate hC h2 _)
  unfold walkF
  omega

end Lemma.Link.QueryWorld
