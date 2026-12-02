module
public import Proofs.Machine.ScanAbsorb
public import Proofs.Machine.Intern
public import Proofs.Machine.ScanSem
public import Proofs.Steps.GivenAccess

/-! Package M3 (the sweep scan): `with_member_places`, the places of the members of an instance,
each once, and the cells that they add to the heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The places of the members of an instance, as the Lean makes them. -/
def memberPlacesS (J : Instance) (ms : List MemberDecl) : List Place :=
  ms.map fun m => ⟨J.frame m.label, m.expr⟩

theorem scan_forall₂_get? {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) (i : Nat) (x : β) (hx : l2[i]? = some x) :
    ∃ y, l1[i]? = some y ∧ R y x := by
  have hl := List.Forall₂.length_eq h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hi' : i < l1.length := by omega
  exact ⟨l1[i], List.getElem?_eq_getElem hi', (List.forall₂_iff_get.mp h).2 i hi' hi⟩

theorem scan_member_place_small {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {inst label expr : Usize} {J : Instance} {l : Nat} {e : Expr}
    (hw : WfHeap nodes heap.cells.val) (hr : heap.cells.val.length < Usize.max)
    (hcs : CellsSmall heap) (hi : InstanceRep nodes heap.cells.val inst.val J)
    (hl : NatRep label l) (he : ExprRep nodes expr.val e) :
    eval.cells.member_place heap inst label expr ⦃ r =>
      HeapExtends heap r.2 ∧ r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes r.2.cells.val ∧ CellsSmall r.2 ∧
      PlaceRep nodes r.2.cells.val r.1 ⟨J.frame l, e⟩ ∧
      ((∃ j : Nat, heap.cells.val[j]? =
        some (.Frame inst (alloc.vec.Vec.new eval.heap.Bind) (some label))) → r.2 = heap) ⦄ := by
  unfold eval.cells.member_place eval.cells.make_frame
  have hlt := instance_lt hi
  obtain ⟨id, heap', hint, hext, hlen, hwf, hcell, hshape, hfound⟩ :=
    hI heap (.Frame inst (alloc.vec.Vec.new eval.heap.Bind) (some label)) hw hr
      (by simp [cellParts]; exact hlt) (by simp [CellValid]) (by simp [CellInRange])
  rw [hint]
  simp only [bind_ok]
  refine (spec_ok _).mpr ⟨hext, hlen, hwf, gv_cellsSmall_snoc hcs hshape (by simp [CellOk]),
    ⟨.mk hcell (Lists.instanceMono hext hi) .nil hl, he⟩, hfound⟩

/-- The cell that makes a frame is in the heap when the heap has the frame. -/
theorem scan_frame_cell_found {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hw : WfHeap nodes cells) {inst label : Usize} {J : Instance} {l f : Nat}
    (hi : InstanceRep nodes cells inst.val J) (hl : NatRep label l)
    (hf : FrameRep nodes cells f (J.frame l)) :
    ∃ j : Nat, cells[j]? = some (.Frame inst (alloc.vec.Vec.new eval.heap.Bind) (some label)) := by
  have hf' : FrameRep nodes cells f (.mk J [] (some l)) := hf
  cases hf' with
  | mk hc hj hb ho =>
    rename_i j bs o
    have hjinst : j = inst :=
      UScalar.eq_of_val_eq (hw.2.2.2.2.2.1 j.val inst.val J hj hi)
    have hbs : bs = alloc.vec.Vec.new eval.heap.Bind := by
      apply alloc.vec.Vec.ext
      generalize hbl : bs.val = bl at hb
      cases hb
      simp [alloc.vec.Vec.new]
    have ho' : o = some label := by
      cases o with
      | none => exact absurd ho (by simp [OptNatRep])
      | some u =>
        simp only [OptNatRep] at ho
        exact congrArg some (UScalar.eq_of_val_eq (ho.1.trans hl.1.symm))
    exact ⟨f, by rw [hc, hjinst, hbs, ho']⟩

theorem scan_ctx_definition {ctx : eval.context.Ctx} {P : Program}
    (hp : ProgramRep ctx.program P) {d : Usize} {dl : Nat} {D : Definition}
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) :
    eval.context.Ctx.definition ctx d ⦃ r =>
      ∃ rd, r = some rd ∧ DefRep ctx.program.exprs.nodes.val rd D ⦄ := by
  obtain ⟨rd, hrd, hrel⟩ := scan_forall₂_get? hp.1 dl D hD
  unfold eval.context.Ctx.definition
  have hlt : d < alloc.vec.Vec.len ctx.program.definitions := by
    have h1 : d.val < ctx.program.definitions.val.length := by
      rw [hd.1]; exact (List.getElem?_eq_some_iff.mp hrd).1
    simpa [alloc.vec.Vec.len_val] using h1
  have hrd' : ctx.program.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
  simp only [hlt, ite_true, scan_vec_index_ok _ _ _ hrd', bind_ok, spec_ok]
  exact ⟨rd, rfl, hrel⟩

end Lemma.Machine
