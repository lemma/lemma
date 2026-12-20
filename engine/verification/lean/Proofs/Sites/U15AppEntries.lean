module
public import Proofs.Sites.U14UnitVectors
public import Proofs.Sites.U9SiteDefs
public import Proofs.Encode.New

/-! The table of applications of a context whose tables agree with the program (`ApplicationsRep`)
has no more entries than the nodes of the evidence at its spots (each entry is a pair of a definition
and a node its roots reach), and neither has the program more members; so a context of an accepted
program that the machine has room for has what `unit_vectors` needs (`VEnv`, `vEnv_of_ctx`). -/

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

/-- The pairs are the nodes that the roots of each definition reach, summed. -/
theorem reachPairs_length (rp : ir.program.Program) :
    (reachPairs rp).length = prefixCount rp rp.definitions.val.length := by
  unfold reachPairs prefixCount
  rw [List.length_flatMap, List.take_length]
  congr 1
  apply List.ext_getElem (by simp)
  intro d h1 h2
  have hd : d < rp.definitions.val.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.length_map, length_filter_sum]
  simp [rootsAt, List.getElem?_eq_getElem hd, reachedCount]

/-- **The table of applications of a context of a plan has no more entries than the nodes of its
evidence.** -/
theorem app_entries_le_spotNodes {rp : ir.program.Program} {t : eval.context.Tables} {P : Program}
    {A : Annotations} (hprog : ProgramRep rp P) (hshaped : Shaped P A) (h : ApplicationsRep rp t) :
    t.application_of.entries.val.length ≤ Annotations.spotNodes P A := by
  have h1 := app_entries_le rp t h
  rw [reachPairs_length] at h1
  exact h1.trans (prefixCount_le_spotNodes hprog hshaped)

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
    (hP : P.Fits) (hA : Annotations.Fits P A) (hshaped : Shaped P A) : VEnv ctx P A := by
  have hn := app_entries_le_spotNodes hprog hshaped hT.2.2.2.2.1
  have hm := memBefore_le_spotNodes P A
  have hs := hA.2.1
  have hroom := nodeLimit_room.1
  exact ⟨hprog, hP, hann, hwa, hT, appAgree_of ctx hprog hwp.1 hT, by omega⟩

/-- **The context of a heap that stands for `c` has what `unit_vectors` needs** (`VEnv`) when `c`
is representable. -/
theorem vEnv_of_rep {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hctx : CtxRep ctx heap c) (hwc : WfCtx ctx heap) (hrep : c.Fits)
    (hshaped : Shaped c.prog c.ann) : VEnv ctx c.prog c.ann :=
  vEnv_of_ctx hctx.1 hwc.1 hctx.2.1 hwc.2.1 hwc.2.2.2.2 hrep.1 hrep.2.1 hshaped

end Lemma.Link.RoomUnit
