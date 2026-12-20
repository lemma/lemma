module
public import Proofs.Sites.U14UnitVectors
public import Proofs.Sites.U9SiteDefs
public import Proofs.Encode.New

/-! The table of applications of a context whose tables agree with the program (`ApplicationsRep`)
has fewer than `2^64` entries (each entry is a pair of a definition and a node its roots reach, at
most `2^28` per root by `SearchOk`, and the roots are at most the nodes of the annotations at their
spots, `Annotations.Representable`), and the members of the program are at most those nodes; so a
context of a representable program has what `unit_vectors` needs (`VEnv`, `vEnv_of_ctx`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Classical

open Lemma.Link.HeapSpec Lemma.Link.TableSpec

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

/-- The pairs reached are fewer than `2^32` for each root (`SearchOk`). -/
theorem reachPairs_le {rp : ir.program.Program} (hok : SearchOk rp) :
    (reachPairs rp).length ≤ (2 ^ 32 - 1) * (rp.definitions.val.map fun D => (defRoots D).length).sum := by
  unfold reachPairs
  rw [List.length_flatMap]
  have h1 : ∀ d ∈ List.range rp.definitions.val.length,
      (((List.range rp.exprs.nodes.val.length).filter fun e =>
        decide (Reached rp.exprs.nodes.val (rootsAt rp d) e)).map fun e => (d, e)).length ≤
      (2 ^ 32 - 1) * (((rp.definitions.val[d]?).map fun D => (defRoots D).length).getD 0) := by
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

/-- **The table of applications of a context of a plan has fewer than `2^64` entries.** -/
theorem app_entries_lt {rp : ir.program.Program} {t : eval.context.Tables} {P : Program}
    {A : Annotations} (hprog : ProgramRep rp P) (hw : WfExprs rp.exprs.nodes.val)
    (hP : P.Representable) (hA : Annotations.Representable P A) (h : ApplicationsRep rp t) :
    t.application_of.entries.val.length ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
  have hok := Encode.searchOk_of hprog hw hP A
  have h1 := app_entries_le rp t h
  have h2 := reachPairs_le hok
  have h3 := roots_le_spotNodes hprog A
  have h4 := hA.2.1
  unfold nameLimit at h4
  have : (2 ^ 32 - 1) * (rp.definitions.val.map fun D => (defRoots D).length).sum ≤
      (2 ^ 32 - 1) * 4294967295 := Nat.mul_le_mul_left _ (by omega)
  omega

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
        List.sum_le_sum fun m _ => Lemma.Ir.Typing.Ann.size_pos _
    _ ≤ _ := Nat.le_add_right _ _


/-- **A context of a representable program has what `unit_vectors` needs** (`VEnv`). -/
theorem vEnv_of_ctx {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (hprog : ProgramRep ctx.program P) (hwp : WfProgram ctx.program) (hann : AnnRep ctx.annotations P A)
    (hwa : WfAnnotations ctx.annotations) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hP : P.Representable) (hA : Annotations.Representable P A) : VEnv ctx P A := by
  have hn := app_entries_lt hprog hwp.1 hP hA hT.2.2.2.2.1
  have hm := memBefore_le_spotNodes P A
  have hs := hA.2.1
  have hmax := Lemma.Link.Meas.dim_usize_max hP.1
  unfold nameLimit at hs
  exact ⟨hprog, hP, hann, hwa, hT, appAgree_of ctx hprog hwp.1 hT, by omega⟩

/-- **The context of a heap that stands for `c` has what `unit_vectors` needs** (`VEnv`) when `c`
is representable. -/
theorem vEnv_of_rep {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hctx : CtxRep ctx heap c) (hwc : WfCtx ctx heap) (hrep : c.Representable) :
    VEnv ctx c.prog c.ann :=
  vEnv_of_ctx hctx.1 hwc.1 hctx.2.1 hwc.2.1 hwc.2.2.2.2 hrep.1 hrep.2.1

end Lemma.Link.RoomUnit
