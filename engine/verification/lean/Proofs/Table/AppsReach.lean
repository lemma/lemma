module
public import Proofs.Table.AppsTable
public import Proofs.Encode.IntakeLink
public import Proofs.PlanRoom

/-! The nodes that the search for the applications of an accepted program marks, and the parts of them
that it pushes, are no more than the nodes of the evidence at the spots of the program
(`searchRoom_of_shaped`): the evidence has the shape of the expression of its spot, and a node that
the search reaches from the spot is at a place of it. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Encode

/-- A list of nodes that has every node that `i` reaches, and is no longer than `n`; and the parts of
its nodes are fewer than `n`. -/
def Covers (nodes : List ir.program.Node) (i n : Nat) : Prop :=
  ∃ L : List Nat, (∀ k, ReachesOutside nodes i k → k ∈ L) ∧ L.length ≤ n ∧
    (L.map (partsW nodes)).sum + 1 ≤ n

/-- Lists of the nodes that each of some nodes reaches, together. -/
theorem covers_all {nodes : List ir.program.Node} {js ns : List Nat}
    (h : List.Forall₂ (fun j n => Covers nodes j n) js ns) :
    ∃ L : List Nat, (∀ j ∈ js, ∀ k, ReachesOutside nodes j k → k ∈ L) ∧ L.length ≤ ns.sum ∧
      (L.map (partsW nodes)).sum + js.length ≤ ns.sum := by
  induction h with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons hj _ ih =>
    obtain ⟨L, h1, h2, h3⟩ := hj
    obtain ⟨M, m1, m2, m3⟩ := ih
    refine ⟨L ++ M, fun j hj k hk => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact List.mem_append_left _ (h1 k hk)
      · exact List.mem_append_right _ (m1 j hj k hk)
    · simp only [List.length_append, List.sum_cons]; omega
    · simp only [List.map_append, List.sum_append, List.sum_cons, List.length_cons]; omega

/-- The nodes that the node of an expression reaches are covered by evidence of its shape. -/
theorem covers_of_fits {nodes : List ir.program.Node} : ∀ (n : Nat) (a : Ann), a.size ≤ n →
    ∀ (e : Expr) (i : Nat), Ann.Fits a e → ExprRep nodes i e → Covers nodes i a.size := by
  intro n
  induction n with
  | zero =>
    intro a ha
    obtain ⟨r, l, ps⟩ := a
    rw [Lemma.Ir.Typing.Ann.size_node] at ha
    omega
  | succ n ih =>
    intro a ha e i hfit hrep
    obtain ⟨node, hnode, hplain, hbody⟩ := exprRep_partsOutside hrep
    obtain ⟨r, l, ps⟩ := a
    rw [Lemma.Ir.Typing.Ann.size_node] at ha ⊢
    cases hfit with
    | node hl hparts =>
    simp only [Ann.parts] at hl hparts
    have part : ∀ x ∈ ps, x.size ≤ n := fun x hx => by
      have := List.single_le_sum (l := ps.map Ann.size) (by simp) _ (List.mem_map_of_mem hx)
      omega
    have children : ∃ bs : List Ann, (bs.map Ann.size).sum ≤ (ps.map Ann.size).sum ∧
        List.Forall₂ (fun j n => Covers nodes j n) (partsOutside node) (bs.map Ann.size) := by
      cases hb : e.bodyOp? with
      | none =>
        refine ⟨ps, le_rfl, ?_⟩
        have hf := hplain hb
        rw [List.forall₂_map_right_iff]
        rw [List.forall₂_iff_get] at hf ⊢
        refine ⟨hf.1.trans hl.symm, fun k h1 h2 => ?_⟩
        have h3 : k < e.parts.length := by omega
        exact ih _ (part _ (List.get_mem _ _)) _ _
          (hparts (ps.get ⟨k, h2⟩, e.parts.get ⟨k, h3⟩) (by
            rw [List.mem_iff_getElem]
            exact ⟨k, by simp; omega, by simp⟩)) (hf.2 k h1 h3)
      | some lb =>
        obtain ⟨le, b⟩ := lb
        obtain ⟨j, hj, hjrep⟩ := hbody le b hb
        rw [Lemma.Ir.Expr.parts_of_bodyOp hb] at hl hparts
        match ps, hl with
        | [a1, a2], _ =>
          refine ⟨[a1], by simp, ?_⟩
          rw [hj]
          exact .cons (ih a1 (part a1 (by simp)) le j (hparts (a1, le) (by simp)) hjrep) .nil
    obtain ⟨bs, hsum, hcov⟩ := children
    obtain ⟨L, h1, h2, h3⟩ := covers_all hcov
    refine ⟨i :: L, fun k hk => ?_, ?_, ?_⟩
    · cases hk with
      | refl => simp
      | step hn hj hr =>
        rw [hnode] at hn
        obtain rfl := Option.some.inj hn
        exact List.mem_cons_of_mem _ (h1 _ hj k hr)
    · simp only [List.length_cons]; omega
    · have : partsW nodes i = (partsOutside node).length := by simp [partsW, hnode]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The weights of the nodes that a property holds of, each once, are at most those of a list that has
them all. -/
theorem sum_range_le_list (N : Nat) (p : Nat → Prop) [DecidablePred p] (w : Nat → Nat) (L : List Nat)
    (h : ∀ k, p k → k ∈ L) :
    ((List.range N).map fun e => if p e then w e else 0).sum ≤ (L.map w).sum := by
  have hsum : ((List.range N).map fun e => if p e then w e else 0).sum =
      ∑ e ∈ (Finset.range N).filter p, w e := by
    rw [Finset.sum_filter, Finset.sum_range, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [hsum]
  calc ∑ e ∈ (Finset.range N).filter p, w e ≤ ∑ e ∈ L.toFinset, w e :=
        Finset.sum_le_sum_of_subset fun k hk =>
          List.mem_toFinset.mpr (h k (Finset.mem_filter.mp hk).2)
    _ ≤ (L.map w).sum := by
        rw [Finset.sum_list_map_count]
        refine Finset.sum_le_sum fun k hk => ?_
        have : 1 ≤ L.count k := List.count_pos_iff.mpr (List.mem_toFinset.mp hk)
        simpa using Nat.mul_le_mul_right (w k) this

/-- The roots of a definition of the Rust stand for those of the Lean, in their order. -/
theorem defRoots_forall₂ {nodes : List ir.program.Node} {d : Nat} {A : Annotations}
    {D : ir.program.Definition} {Dl : Definition} (hD : DefRep nodes D Dl) :
    List.Forall₂ (fun r rl => ExprRep nodes r.2.val rl.2.1) (defRoots D) (Dl.rootsOf A d) := by
  unfold defRoots Definition.rootsOf
  refine List.rel_append ?_ ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hD.1.imp fun _ _ h => h.2.2.2.1
  · refine List.rel_flatMap hD.2.2 fun t tl ht => ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact ht.2.imp fun _ _ h => h.2

/-- The nodes of the evidence of a definition. -/
def defTrees (A : Annotations) (d : Nat) (D : Definition) : Nat :=
  ((D.rootsOf A d).map fun r => r.2.2.size).sum

theorem defTrees_sum (P : Program) (A : Annotations) :
    (P.definitions.zipIdx.map fun p => defTrees A p.2 p.1).sum = Annotations.spotNodes P A := by
  unfold Annotations.spotNodes defTrees Definition.rootsOf
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp [List.flatMap, List.sum_flatten, Function.comp_def]

/-- The nodes that the roots of a definition reach, and the parts of these nodes, are no more than
the nodes of its evidence. -/
theorem reached_le_trees {nodes : List ir.program.Node} {d : Nat} {A : Annotations}
    {D : ir.program.Definition} {Dl : Definition} (hD : DefRep nodes D Dl)
    (hfit : ∀ r ∈ Dl.roots A d, Ann.Fits r.2 r.1) :
    reachedCount nodes (defRoots D) ≤ defTrees A d Dl ∧
      reachedParts nodes (defRoots D) ≤ defTrees A d Dl := by
  classical
  have hcov : List.Forall₂ (fun j n => Covers nodes j n) ((defRoots D).map fun r => r.2.val)
      ((Dl.rootsOf A d).map fun r => r.2.2.size) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    have h := defRoots_forall₂ (d := d) (A := A) hD
    rw [List.forall₂_iff_get] at h ⊢
    refine ⟨h.1, fun k h1 h2 => ?_⟩
    exact covers_of_fits _ _ le_rfl _ _
      (hfit ((Dl.rootsOf A d).get ⟨k, h2⟩).2 (List.mem_map_of_mem (List.get_mem _ _))) (h.2 k h1 h2)
  obtain ⟨L, h1, h2, h3⟩ := covers_all hcov
  have hall : ∀ k, Reached nodes (defRoots D) k → k ∈ L := fun k ⟨r, hr, hk⟩ =>
    h1 _ (List.mem_map_of_mem hr) k hk
  constructor
  · refine (sum_range_le_list _ _ (fun _ => 1) L hall).trans ?_
    simpa [defTrees] using h2
  · refine (sum_range_le_list _ _ (partsW nodes) L hall).trans ?_
    unfold defTrees
    omega

/-- The nodes that the roots of the definitions before `d` reach are no more than the nodes of the
evidence of these definitions. -/
theorem prefixCount_le_trees {rp : ir.program.Program} {P : Program} {A : Annotations}
    (h : ProgramRep rp P) (hshaped : Shaped P A) (d : Nat) :
    prefixCount rp d ≤ ((P.definitions.zipIdx.take d).map fun p => defTrees A p.2 p.1).sum := by
  have hlen := h.1.length_eq
  unfold prefixCount
  refine List.Forall₂.sum_le_sum ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_iff_get]
  refine ⟨by simp [hlen], fun k h1 h2 => ?_⟩
  have hk : k < P.definitions.length := by simp at h2; omega
  have hk' : k < rp.definitions.val.length := by omega
  have hrep := (List.forall₂_iff_get.mp h.1).2 k hk' hk
  have := (reached_le_trees (d := k) (A := A) hrep
    (hshaped k _ (List.getElem?_eq_getElem hk))).1
  simpa using this

/-- The entries of the table of the applications of an accepted program are no more than the nodes
of its evidence. -/
theorem prefixCount_le_spotNodes {rp : ir.program.Program} {P : Program} {A : Annotations}
    (h : ProgramRep rp P) (hshaped : Shaped P A) :
    prefixCount rp rp.definitions.val.length ≤ Annotations.spotNodes P A := by
  have := prefixCount_le_trees h hshaped rp.definitions.val.length
  rw [← defTrees_sum, h.1.length_eq] at *
  simpa [List.take_of_length_le] using this

/-- A machine that has room for the evidence of an accepted program has the room of the search for its
applications. -/
theorem searchBounds_of_shaped {rp : ir.program.Program} {P : Program} {A : Annotations}
    (h : ProgramRep rp P) (hshaped : Shaped P A) (hA : Annotations.Fits P A) :
    SearchRoom rp ∧ SearchFits rp := by
  have hroom := nodeLimit_room
  have hspots := hA.2.1
  suffices bound : ∀ d D, rp.definitions.val[d]? = some D →
      reachedParts rp.exprs.nodes.val (defRoots D) < nodeLimit ∧
      prefixCount rp d + reachedCount rp.exprs.nodes.val (defRoots D) < nodeLimit by
    constructor
    · intro d D hD
      obtain ⟨parts,entries⟩ := bound d D hD
      exact ⟨by omega,by omega⟩
    · intro d D hD
      obtain ⟨parts,entries⟩ := bound d D hD
      exact ⟨parts,entries⟩
  intro d D hD
  have hd : d < rp.definitions.val.length := (List.getElem?_eq_some_iff.mp hD).1
  have hd' : d < P.definitions.length := by rw [← h.1.length_eq]; exact hd
  have hrep : DefRep rp.exprs.nodes.val D P.definitions[d] := by
    have := (List.forall₂_iff_get.mp h.1).2 d hd hd'
    rw [List.getElem?_eq_getElem hd] at hD
    obtain rfl := Option.some.inj hD
    simpa using this
  obtain ⟨-, h2⟩ := reached_le_trees (d := d) (A := A) hrep
    (hshaped d _ (List.getElem?_eq_getElem hd'))
  have hle : defTrees A d P.definitions[d] ≤ Annotations.spotNodes P A := by
    rw [← defTrees_sum]
    refine List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨(P.definitions[d], d), ?_, rfl⟩)
    exact List.mem_of_getElem? (i := d) (by simp [hd'])
  have hall := prefixCount_le_spotNodes h hshaped
  refine ⟨by omega, ?_⟩
  rw [← prefixCount_succ hD]
  have := prefixCount_mono rp (show d + 1 ≤ rp.definitions.val.length by omega)
  omega

theorem searchRoom_of_shaped {rp : ir.program.Program} {P : Program} {A : Annotations}
    (h : ProgramRep rp P) (hshaped : Shaped P A) (hA : Annotations.Fits P A) : SearchRoom rp :=
  (searchBounds_of_shaped h hshaped hA).1

end Lemma.Link.TableSpec
