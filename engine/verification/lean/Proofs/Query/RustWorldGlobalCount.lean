module
public import Proofs.Query.RustWorldGlobalEnd
public import Proofs.Query.RustWorldGlobalUnits
public import Proofs.Sites.U7Tables
public import Proofs.Sites.U9SiteDefs
public import Proofs.Sites.U15AppEntries

/-! The quantities of `global_reads_of` that are of the program, not of the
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
