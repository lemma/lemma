module
public import Proofs.ExecutionExpected
public import Proofs.ExecutionWords

/-! A borrowed type is compared on a hit. On a miss, the type is
published only after the nested copy, the slot and the source cell
have all been granted. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {cells limit : Nat}
    {c : Ctx} {t : Ty} {raw : ir.syntax.Ty} {d : Nat} {owner id : Usize}

private theorem publish_shape (ready : heap.Heap)
    (room : ready.types.val.length < Usize.max)
    (step : ready.insert_new (.Source owner (.Shape raw)) = ok (id,out)) :
    ∃ types, ready.types.push raw = ok types ∧
      (do let hash ← heap.hash_draft (.Source owner (.Shape raw))
          ({ready with types} : heap.Heap).publish (.Source owner (.Shape ready.types.len)) hash) =
        ok (id,out) := by
  obtain ⟨types,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec ready.types raw room)
  have size : types.len.val = ready.types.val.length + 1 := by
    change types.val.length = _
    rw [contents]; simp
  obtain ⟨slot,minus,slotEq⟩ := usize_sub_ok (x := types.len) (y := 1#usize) (by rw [size]; simp)
  have eq : slot = ready.types.len := by
    apply UScalar.eq_of_val_eq
    rw [slotEq,size,alloc.vec.Vec.len_val]
    simp
  refine ⟨_,push,?_⟩
  simpa only [heap.Heap.insert_new,heap.Heap.place,heap.Heap.put_req,copy_ty_ok,bind_ok,
    push,minus,eq,uncurry_apply_pair] using step

theorem StrictHost.shape_source (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (setup : Setup c c.ann) (program : planWork c.prog c.ann ≤ limit)
    (rep : TyRep raw t) (valid : t.WF c.prog d)
    (few : h.types.val.length ≤ h.cells.val.length)
    (size : h.cells.val.length ≤ cells + 1) (room : cells + 4 ≤ Usize.max)
    (source : h.intern (.Source owner (.Shape raw)) = ok (id,out)) :
    ∃ writes, StrictWrites cells (6 * limit) writes ∧ ∃ next,
      (h.try_shape host owner raw state = ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason, h.try_shape host owner raw state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  have original := source
  unfold heap.Heap.intern at original
  obtain ⟨hit,find,run⟩ := (bind_eq_ok ..).mp original
  simp only [heap.Heap.try_shape,find,bind_ok]
  cases hit with
  | some k =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨_,.expected .empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | none =>
    obtain ⟨_,copy,next,⟨made,active,granted⟩ | ⟨reason,denied,stop⟩⟩ :=
      b.expected_copy width here paid setup program rep valid cells
    case inr =>
      refine ⟨_,copy,next,.inr ⟨reason,?_,stop⟩⟩
      simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    obtain ⟨growth,physical⟩ := b.typeSlots h.types active
    obtain ⟨⟨decision,s,v⟩,reserve,same,status⟩ := spec_imp_exists
      (Growth.reserve_next physical active granted width (by omega))
    change v = h.types at same
    subst v
    have stored := copy.append (.expected (.slot (g := growth) (n := h.types.val.length)
      b.expectedSize (by omega)))
    simp only [made,bind_ok,uncurry_apply_pair,reserve,core.result.Result.Insts.CoreOpsTry.branch]
    cases decision with
    | Err reason =>
      obtain ⟨kind,failed⟩ := status
      have refusal := failed []
      rw [List.append_nil, List.append_assoc] at refusal
      refine ⟨_,stored,s,.inr ⟨reason,?_,growthStop_of kind refusal⟩⟩
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok slotGranted =>
      obtain ⟨alive,pass,_⟩ := status
      obtain ⟨g,cap,physical⟩ := b.collect.bare (h := h) (.Source owner (.Shape raw))
        alive pass (by omega)
      have slots := physical.slots find
      have cell := physical.cells find s (by simpa using alive)
      simp only [List.append_nil] at slots cell
      have charge := stored.append (.store (n := 0) (size := 8) (Nat.zero_le _) (by decide)
        (.bare (h := h) (d := .Source owner (.Shape raw)) (cap := cap) (g := g)
          b.collect.cellSize b.collect.wordSize (by omega)))
      obtain ⟨u,answer⟩ := cell_space_same width alive pass source find slots cell
      refine ⟨_,charge,u,?_⟩
      simp only [bareEvents,cellStorage,find,
        show (okOpt (ok (none : Option Usize))).join = none from rfl,Option.map_none,Option.isSome_none,
        Bool.false_eq_true,ite_false,List.nil_append]
      rcases answer with ⟨ready,start,grown,done,alive',pass'⟩ | ⟨reason,stop,failure⟩
      · have kept : ready.types = h.types := by
          rcases grown with rfl | eq
          · rfl
          obtain ⟨_,rfl⟩ := grow_index_only eq
          rfl
        obtain ⟨types,push,publish⟩ := publish_shape ready (by rw [kept]; omega) done
        refine .inl ⟨?_,by simpa only [newCellEvents,List.append_assoc] using alive',
          by simpa only [newCellEvents,List.append_assoc] using pass'⟩
        obtain ⟨hash,read,act⟩ := (bind_eq_ok ..).mp publish
        simp only [start,bind_ok,uncurry_apply_pair]
        simp [push,read,← kept,act,uncurry]
      · refine .inr ⟨reason,?_,by simpa only [newCellEvents,List.append_assoc] using failure⟩
        simp [stop,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

end Lemma.Ir.Execution
