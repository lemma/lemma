module
public import Proofs.Encode.New
public import Proofs.Plan.BoundSize

/-! The application search records a node at most once per definition. Each visited
node is represented by an occurrence in that definition's checked evidence. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Encode

theorem reachedCount_le_occurrences {nodes : List ir.program.Node}
    (hw : WfExprs nodes) {D : ir.program.Definition} {Dl : Definition}
    {A : Annotations} {d : Nat} (rep : DefRep nodes D Dl)
    (fits : ∀ r ∈ Dl.roots A d, Ann.Fits r.2 r.1) :
    TableSpec.reachedCount nodes (defRoots D) ≤ (Dl.occs A d 0).length := by
  unfold TableSpec.reachedCount
  refine le_trans (reached_count_le (es := (Dl.occs A d 0).map Prod.fst) hw.2.1 ?_) (by simp)
  rintro k ⟨r, hr, reach⟩
  obtain ⟨rl, root, expr, -⟩ := defRoots_rep (A := A) (d := d) rep hr
  obtain ⟨x, hx, outside⟩ := nodeReach_outreach expr reach
  have member : rl.2 ∈ Dl.roots A d := List.mem_map.mpr ⟨rl, root, rfl⟩
  obtain ⟨o, ho, -, he⟩ := (occ_outreach (F := 0) (fits _ member) x).mpr outside
  exact ⟨x, hx, List.mem_map.mpr ⟨o, List.mem_flatMap.mpr ⟨_, member, ho⟩, he⟩⟩

private theorem occurrences_of_plan {P : Program} {A : Annotations} (size : ¬ TooLarge P A) :
    (P.definitions.zipIdx.map fun p => (p.1.occs A p.2 0).length).sum ≤ largest :=
  Nat.le_of_not_gt fun h => size (.inr (.inr (.inl h)))

theorem members_of_plan {rp : ir.program.Program} {P : Program} {A : Annotations}
    (rep : ProgramRep rp P) (size : ¬ TooLarge P A) :
    (rp.definitions.val.map fun D => D.members.val.length).sum ≤ largest := by
  have count := occurrences_of_plan size
  rw [sum_forall₂_length (f := fun D : ir.program.Definition => D.members.val.length)
    (g := fun D : Definition => D.members.length) (fun _ _ h => h.1.length_eq) rep.1]
  conv_lhs => rw [← List.zipIdx_map_fst 0 P.definitions, List.map_map]
  refine le_trans (List.sum_le_sum ?_) count
  rintro ⟨D, i⟩ _
  change D.members.length ≤ (D.occs A i 0).length
  have root : D.members.length ≤ (D.roots A i).length := by
    simp [Definition.roots, Definition.rootsOf]
  apply root.trans
  rw [Definition.occs, List.length_flatMap]
  conv_lhs => rw [show (D.roots A i).length = ((D.roots A i).map fun _ => 1).sum by simp]
  apply List.sum_le_sum
  intro r _
  simp [Expr.occ, Expr.occFuel]

theorem prefixCount_of_plan {rp : ir.program.Program} {P : Program} {A : Annotations}
    (rep : ProgramRep rp P) (hw : WfExprs rp.exprs.nodes.val)
    (shape : Shaped P A) (size : ¬ TooLarge P A) :
    TableSpec.prefixCount rp rp.definitions.val.length ≤ largest := by
  have count := occurrences_of_plan size
  rw [sum_zipIdx_occs P A List.length] at count
  let f := fun D : ir.program.Definition => TableSpec.reachedCount rp.exprs.nodes.val (defRoots D)
  let g := fun i : Nat => (rp.definitions.val[i]?).elim 0 f
  have eq : rp.definitions.val.map f = (List.range P.definitions.length).map g := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < rp.definitions.val.length
    · have h' := rep.1.length_eq ▸ h
      simp [g, h, h']
    · have h' : ¬ i < P.definitions.length := by rw [← rep.1.length_eq]; exact h
      simp [h, h']
  have le : ((List.range P.definitions.length).map g).sum ≤ largest := by
    refine le_trans (List.sum_le_sum ?_) count
    intro i hi
    have inRange := List.mem_range.mp hi
    have hd := List.getElem?_eq_getElem inRange
    obtain ⟨D, hD, hrep⟩ := Lemma.Link.forall₂_getElem?' rep.1 hd
    simpa [g, f, hD, occsAt, hd] using
      reachedCount_le_occurrences hw hrep (shape i _ hd)
  unfold TableSpec.prefixCount
  rw [List.take_length, eq]
  exact le

theorem searchRoom_of_plan {rp : ir.program.Program} {P : Program} {A : Annotations}
    (rep : ProgramRep rp P) (hw : WfExprs rp.exprs.nodes.val)
    (shape : Shaped P A) (size : ¬ TooLarge P A)
    (parts : 1 + TableSpec.partsTotal rp.exprs.nodes.val ≤ Usize.max) :
    TableSpec.SearchRoom rp := by
  apply TableSpec.SearchRoom.of_counts parts
  have := prefixCount_of_plan rep hw shape size
  have : largest + 2 ≤ Usize.max := by unfold largest; scalar_tac
  omega

/-- Interned size nodes have no children. The stack bound checked on the incoming
program therefore still applies to the prepared application table. -/
theorem NewInv.partsTotal {before after : ir.program.Exprs} (inv : NewInv before after) :
    TableSpec.partsTotal after.nodes.val ≤
      (before.nodes.val.map fun n => (nodeParts n).length).sum := by
  obtain ⟨suffix, hs⟩ := inv.prefix_
  unfold TableSpec.partsTotal
  rw [← hs, List.map_append, List.sum_append]
  have zero : (suffix.map fun n => (partsOutside n).length).sum = 0 := by
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨node, hm, rfl⟩ := List.mem_map.mp hn
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨m, u, rfl⟩ := inv.sizeOf (before.nodes.val.length + i) node (by omega)
      (by rw [← hs, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hi)
    rfl
  rw [zero, Nat.add_zero]
  apply List.sum_le_sum
  intro node hn
  cases node <;> simp [partsOutside, nodeParts]
  case Given l fallback => cases fallback <;> simp

theorem preparedRoom_of_counts {d : CtxData} {c : Ctx} (rep : CtxDataRep d c)
    (shape : Shaped c.prog c.ann) (size : ¬ TooLarge c.prog c.ann)
    (nodes : d.program.exprs.nodes.val.length + (defsPairs d.program.definitions.val).length + 1 ≤
      Usize.max)
    (tables : (d.program.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max)
    (annotations : d.annotations.members.val.length + 1 ≤ Usize.max)
    (stack : 1 + (d.program.exprs.nodes.val.map fun n => (nodeParts n).length).sum ≤ Usize.max) :
    PreparedRoom d := by
  have cap : largest + 1 ≤ Usize.max := by unfold largest; scalar_tac
  have members := (Nat.add_le_add_right (members_of_plan rep.1 size) 1).trans cap
  refine ⟨nodes, members, tables, annotations, ?_⟩
  intro p call
  obtain ⟨hpr, hwp, -, -, -, -, -, -, -, hsl⟩ := rep
  have valid : ∀ n ∈ d.program.exprs.nodes.val, NodeValid n := fun n hn => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
    exact hwp.1.2.2 i n hi
  obtain ⟨q, hq, E, rfl, inv, validE, prefix_, -, -⟩ :=
    spec_imp_exists (intern_sizes_spec d.program valid hwp.1 (defsPairs_names hpr) hwp.2 hsl nodes)
  rw [hq] at call
  obtain rfl := Result.ok_injective call
  apply searchRoom_of_plan (programRep_mono hpr prefix_) (wfExprs_new hwp.1 inv validE) shape size
  exact (Nat.add_le_add_left inv.partsTotal 1).trans stack

end Lemma.Link.Encode
