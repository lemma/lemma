module
public import Proofs.Table.AppsOrder
public import Proofs.Table.AppsStep
public import Specification.Ir.MissingList

/-! The order of the names in the table of applications: the entries of a definition name its
applications in the order in which the search marks them, each name once (`Named`). A mark keeps it
(`named_mark`, `named_insert`), and the marked nodes of the walks from the roots of a definition are
`visited`, whose names are those of the order of the search from the roots, one after the other
(`firstNames_visited`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Encode Lemma.Ir

/-- The name of the application that the node `i` is. -/
def nameAt (nodes : List ir.program.Node) (i : Nat) : Option Nat :=
  ((nodes[i]?).bind appName).map (·.val)

/-- The names of the applications among the nodes `V`, each once, in the order of `V`. -/
def firstNames (nodes : List ir.program.Node) (V : List Nat) : List Nat :=
  (V.filterMap (nameAt nodes)).foldl keepFirst []

/-- The names of the entries of the definition `a`, in the order of the entries. -/
def entryNames (kt : eval.table.KeyTable) (a : Nat) : List Nat :=
  (kt.entries.val.filter (fun e => decide (e.key.1.val = a))).map (fun e => e.key.2.1.val)

/-- The nodes that the walks from the roots `R` mark, in their order. -/
def visited (nodes : List ir.program.Node) (R : List (Option Usize × Usize)) : List Nat :=
  R.foldl (fun V r => V ++ dedupEx V (outsideOrder nodes r.2.val)) []

/-- The entries of each definition before `d` name the applications in the order of the walks from
its roots, and those of `d` name the applications among the marked nodes `V`, in their order. -/
def Named (rp : ir.program.Program) (d : Nat) (kt : eval.table.KeyTable) (V : List Nat) : Prop :=
  (∀ a D, a < d → rp.definitions.val[a]? = some D →
    entryNames kt a = firstNames rp.exprs.nodes.val (visited rp.exprs.nodes.val (defRoots D))) ∧
  entryNames kt d = firstNames rp.exprs.nodes.val V

theorem mem_keepFirst {seen : List Nat} {n x : Nat} :
    x ∈ keepFirst seen n ↔ x ∈ seen ∨ x = n := by
  unfold keepFirst
  split
  · next h => exact ⟨.inl, fun h' => h'.elim id fun e => e ▸ h⟩
  · simp

theorem mem_foldl_keepFirst {x : Nat} : ∀ (l acc : List Nat),
    x ∈ l.foldl keepFirst acc ↔ x ∈ acc ∨ x ∈ l
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, mem_foldl_keepFirst l, mem_keepFirst, List.mem_cons, or_assoc]

theorem firstNames_append {nodes : List ir.program.Node} (V : List Nat) (x : Nat) :
    firstNames nodes (V ++ [x]) = match nameAt nodes x with
      | some n => keepFirst (firstNames nodes V) n
      | none => firstNames nodes V := by
  unfold firstNames
  rw [List.filterMap_append, List.foldl_append]
  cases h : nameAt nodes x <;> simp [h]

theorem firstNames_dedupEx {nodes : List ir.program.Node} : ∀ (l V : List Nat),
    firstNames nodes (V ++ dedupEx V l) =
      (l.filterMap (nameAt nodes)).foldl keepFirst (firstNames nodes V)
  | [], V => by simp [dedupEx]
  | a :: l, V => by
    simp only [dedupEx]
    split
    · next ha =>
      rw [firstNames_dedupEx l V]
      cases hn : nameAt nodes a with
      | none => rw [List.filterMap_cons_none hn]
      | some n =>
        have mem : n ∈ firstNames nodes V := by
          unfold firstNames
          rw [mem_foldl_keepFirst]
          exact .inr (List.mem_filterMap.mpr ⟨a, ha, hn⟩)
        rw [List.filterMap_cons_some hn, List.foldl_cons, keepFirst, ite_eq_left mem]
    · next ha =>
      have h := firstNames_dedupEx (nodes := nodes) l (V ++ [a])
      rw [List.append_assoc, List.singleton_append] at h
      rw [h, firstNames_append]
      cases hn : nameAt nodes a with
      | none => rw [List.filterMap_cons_none hn]
      | some n => rw [List.filterMap_cons_some hn, List.foldl_cons]

theorem firstNames_walks {nodes : List ir.program.Node} : ∀ (R : List (Option Usize × Usize))
    (V : List Nat), firstNames nodes
        (R.foldl (fun V r => V ++ dedupEx V (outsideOrder nodes r.2.val)) V) =
      ((R.flatMap fun r => outsideOrder nodes r.2.val).filterMap (nameAt nodes)).foldl keepFirst
        (firstNames nodes V)
  | [], V => by simp
  | r :: R, V => by
    rw [List.foldl_cons, firstNames_walks R, firstNames_dedupEx, List.flatMap_cons,
      List.filterMap_append, List.foldl_append]

/-- The names of the marked nodes are the names of the order of the search from the roots, one
after the other, each once. -/
theorem firstNames_visited (nodes : List ir.program.Node) (R : List (Option Usize × Usize)) :
    firstNames nodes (visited nodes R) =
      ((R.flatMap fun r => outsideOrder nodes r.2.val).filterMap (nameAt nodes)).foldl
        keepFirst [] := firstNames_walks R []

theorem mem_walks {nodes : List ir.program.Node} (hb : PartsBelow nodes) {e : Nat} :
    ∀ (R : List (Option Usize × Usize)) (V : List Nat),
      e ∈ R.foldl (fun V r => V ++ dedupEx V (outsideOrder nodes r.2.val)) V ↔
        e ∈ V ∨ Reached nodes R e
  | [], V => by simp [Reached]
  | r :: R, V => by
    have step : e ∈ V ++ dedupEx V (outsideOrder nodes r.2.val) ↔
        e ∈ V ∨ ReachesOutside nodes r.2.val e := by
      rw [List.mem_append]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (reach_of_mem_order _ _ _ (mem_of_mem_dedupEx _ _ _ h))
      · rintro (h | h)
        · exact .inl h
        · exact mem_dedupEx_or _ _ _ (mem_order_of_reach hb h _ (by omega))
    rw [List.foldl_cons, mem_walks hb R, step, or_assoc]
    simp [Reached]

/-- The marked nodes are those that the roots reach. -/
theorem mem_visited {nodes : List ir.program.Node} (hb : PartsBelow nodes)
    {R : List (Option Usize × Usize)} {e : Nat} : e ∈ visited nodes R ↔ Reached nodes R e := by
  simpa [visited] using mem_walks hb R []

theorem visited_succ {nodes : List ir.program.Node} {R : List (Option Usize × Usize)} {k : Nat}
    {owner : Option Usize} {ρ : Usize} (hR : R[k]? = some (owner, ρ)) :
    visited nodes (R.take (k + 1)) = visited nodes (R.take k) ++
      dedupEx (visited nodes (R.take k)) (outsideOrder nodes ρ.val) := by
  unfold visited
  rw [List.take_add_one, hR, List.foldl_append]
  rfl

theorem run_empty {nodes : List ir.program.Node} {V W : List Nat} (h : Run nodes V [] W) :
    V = W := by
  cases h with
  | nil => rfl

/-- A table without a value for the keys of a definition has no entry of it. -/
theorem entryNames_nil {kt : eval.table.KeyTable} {a : Nat}
    (h : ∀ n c, keyGet kt a n c = none) : entryNames kt a = [] := by
  unfold entryNames
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he same
  have key : e.key.1.val = a := by simpa using same
  have := h e.key.2.1.val e.key.2.2.val
  rw [keyGet_eq, Option.map_eq_none_iff, List.find?_eq_none] at this
  exact this e he (by simp [keyIs, key])

/-- A mark of a node that is no application adds no name. -/
theorem named_mark {rp : ir.program.Program} {d x : Nat} {kt : eval.table.KeyTable} {V : List Nat}
    {node : ir.program.Node} (h : Named rp d kt V) (hx : rp.exprs.nodes.val[x]? = some node)
    (absent : appName node = none) : Named rp d kt (V ++ [x]) := by
  refine ⟨h.1, ?_⟩
  rw [firstNames_append, show nameAt rp.exprs.nodes.val x = none by simp [nameAt, hx, absent]]
  exact h.2

/-- A mark of an application inserts its name, which is added after the names of the definition
when it is not among them. -/
theorem named_insert {rp : ir.program.Program} {d x : Nat} {kt kt2 : eval.table.KeyTable}
    {V : List Nat} {node : ir.program.Node} {nm du lu : Usize} {b1 : Bool}
    (h : Named rp d kt V) (hx : rp.exprs.nodes.val[x]? = some node)
    (named : appName node = some nm) (hdu : du.val = d)
    (hc : ∀ n c, c ≠ 0 → keyGet kt d n c = none)
    (hins : Inserted kt (du, nm, 0#usize) lu (b1, kt2)) : Named rp d kt2 (V ++ [x]) := by
  have called : nameAt rp.exprs.nodes.val x = some nm.val := by simp [nameAt, hx, named]
  have memE : nm.val ∈ entryNames kt d ↔ ∃ e ∈ kt.entries.val, e.key = (du, nm, 0#usize) := by
    unfold entryNames
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨e, ⟨he, h1⟩, h2⟩
      refine ⟨e, he, ?_⟩
      have h3 : e.key.2.2.val = 0 := by
        by_contra ne
        have gone := hc nm.val e.key.2.2.val ne
        rw [keyGet_eq, Option.map_eq_none_iff, List.find?_eq_none] at gone
        exact gone e he (by simp [keyIs, h1, h2])
      exact Prod.ext (usize_ext (h1.trans hdu.symm)) (Prod.ext (usize_ext h2) (usize_ext (by simpa using h3)))
    · rintro ⟨e, he, key⟩
      exact ⟨e, ⟨he, by rw [key]; exact hdu⟩, by rw [key]⟩
  rcases hins with ⟨rfl, fresh, he⟩ | ⟨rfl, old, he⟩
  · have he : kt2.entries.val = kt.entries.val ++ [⟨(du, nm, 0#usize), lu⟩] := he
    have not : nm.val ∉ entryNames kt d := fun m => by
      obtain ⟨e, mem, key⟩ := memE.mp m
      exact fresh e mem key
    constructor
    · intro a D ha hD
      rw [← h.1 a D ha hD]
      unfold entryNames
      rw [he, List.filter_append]
      simp [show ¬ du.val = a by omega]
    · rw [firstNames_append, called]
      dsimp only
      rw [← h.2, keepFirst, ite_eq_right not]
      unfold entryNames
      rw [he, List.filter_append]
      simp [hdu]
  · obtain rfl : kt2 = kt := he
    refine ⟨h.1, ?_⟩
    rw [firstNames_append, called]
    dsimp only
    rw [← h.2, keepFirst, ite_eq_left (memE.mpr old)]

end Lemma.Link.TableSpec
