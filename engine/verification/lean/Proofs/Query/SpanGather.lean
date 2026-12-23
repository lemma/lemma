module
public import Proofs.Query.SpanEuclid
import all Proofs.Query.SpanRows
import all Proofs.Query.SpanEuclid

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open eval.query.hnf QueryHnf plan.occurrences.Direct.Insts Lemma.Size

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize}
    (physical : FreshHost U32 host m live 4#usize)
    (native : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)


open Hnf
variable (fresh : FreshHost Integer host m live stride)
include physical native fresh

theorem span_gather_row {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) {acc : alloc.vec.Vec Integer} {source : Slice Integer}
    {column width : Usize} {a b : List Int} {n : Nat}
    (ha : RowRep acc.val a) (hb : RowRep source.val b)
    (hla : a.length = width.val) (hlb : b.length = width.val) (hc : column.val < width.val)
    (bits : euclidBits width.val column.val a b ≤ n) (room : 2 * n ≤ stepRoom)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1)) :
    ∃ x y, gather_row (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      () acc source column width = ok (.Ok (x,y),()) ∧
      RowRep x.val (Hnf.euclid width.val column.val a b).1 ∧
      gather_row (plan.premises.TableBuffer.Blanket _ host)
        (plan.premises.TableBuffer.Blanket _ host) state acc source column width ⦃ r =>
        WorldEnded m live prior _root_.id (ok (.Ok (x,y),())) (r.1,(),r.2) ⦄ := by
  obtain ⟨⟨r,⟨⟩⟩,call,row,eq,hrow⟩ := spec_imp_exists (copied_spec source width hb hlb.ge)
  dsimp only at eq
  subst r
  rw [copied_eq hlb] at hrow
  obtain ⟨⟨x,y⟩,eu,hx,-⟩ := span_result (euclid_rust_spec acc row column width ha hrow hla hlb hc)
    (euclid_size ha hrow hla hlb hc bits) room
  unfold gather_row
  refine ⟨x,y,by simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,eu],hx,?_⟩
  have bbits := (euclidBits_le bits).2.1
  refine WorldEnded.stage paid (span_copied physical native here paid fresh hb
    (by omega) width hlb.ge fit) call (by
      intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rw [← eu]
  exact span_euclid physical native fresh active pass ha hrow hla hlb hc bits room fit

theorem span_gather_loop {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) {rest : Slice (alloc.vec.Vec Integer)} {column width : Usize}
    {R : List (List Int)} {n : Nat} (hR : RowsRep rest.val R)
    (hRl : ∀ r ∈ R, r.length = width.val) (hc : column.val < width.val)
    (room : 2 * n ≤ stepRoom) (fit : width.val * stride.val < 2 ^ (m.bits - 1))
    (acc : alloc.vec.Vec Integer) (others : alloc.vec.Vec (alloc.vec.Vec Integer))
    (j : Usize) (count : others.val.length = j.val) {a : List Int}
    (ha : RowRep acc.val a) (hla : a.length = width.val)
    (bits : gatherBits width.val column.val a (R.drop j.val) ≤ n) :
    gather_loop (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state rest column width acc others j ⦃ r =>
      WorldEnded m live prior _root_.id
        (gather_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          () rest column width acc others j) (r.1,(),r.2) ⦄ := by
  unfold gather_loop
  rw [loop.eq_1]
  conv in (loop _ ((),acc,others,j)) => rw [loop.eq_1]
  dsimp only
  rw [gather_loop.body,gather_loop.body]
  by_cases lt : j < Slice.len rest
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .unchanged here paid
  have hi : j.val < rest.val.length := by scalar_tac
  have hj : j.val < R.length := by rwa [← hR.length_eq]
  have hv : RowRep (rest.val[j.val]).val R[j.val] :=
    (List.forall₂_iff_get.mp hR).2 j.val hi hj
  have hlen := hRl _ (List.getElem_mem hj)
  rw [List.drop_eq_getElem_cons hj,gatherBits] at bits
  obtain ⟨x,y,call,hx,checked⟩ := span_gather_row physical native fresh here paid
    (source := rest.val[j.val].deref) ha (by simpa using hv) hla hlen hc
    (le_trans (le_max_left _ _) bits) room fit
  have hn := rest.property
  obtain ⟨k,inc,step⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
  have hk : k.val = j.val + 1 := by simpa using step
  simp only [lt,ite_true,slice_index_ok (x := rest.val[j.val]) (List.getElem?_eq_getElem hi),
    bind_ok,Std.bind_assoc]
  refine WorldEnded.stage paid checked rfl (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  obtain ⟨next,push,v⟩ := gv_push_ok others y (by omega)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,push,inc]
  exact span_gather_loop active pass hR hRl hc room fit x next k (by simp [v,hk,count]) hx
    (euclid_length hla hlen).1 (by rw [hk]; exact (le_max_right _ _).trans bits)
termination_by R.length - j.val
decreasing_by omega

include here paid

theorem span_gather {header : Usize} (headers : FreshHost (alloc.vec.Vec Integer) host m live header)
    {rest : Slice (alloc.vec.Vec Integer)} {column width : Usize}
    {R : List (List Int)} {n : Nat} (hR : RowsRep rest.val R)
    (hRl : ∀ r ∈ R, r.length = width.val) (hc : column.val < width.val)
    (bits : gatherBits width.val column.val (Hnf.zeros width.val) R ≤ n)
    (room : 2 * n ≤ stepRoom) (fit : width.val * stride.val < 2 ^ (m.bits - 1))
    (rows : rest.val.length * header.val < 2 ^ (m.bits - 1)) :
    eval.query.hnf.gather (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      state rest column width ⦃ r =>
      WorldEnded m live prior _root_.id
        (eval.query.hnf.gather (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          (Lemma_irPlanPremisesTableBuffer _) () rest column width) (r.1,(),r.2) ⦄ := by
  unfold eval.query.hnf.gather
  obtain ⟨⟨r,⟨⟩⟩,call,acc,eq,hacc⟩ := spec_imp_exists (zeros_spec width)
  dsimp only at eq
  subst r
  refine WorldEnded.stage paid (span_zeros native here paid fresh width fit) call (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.stage pass (WorldEnded.reserve_row headers native active pass
    rest.len (by simpa using rows)) rfl (by intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro next history' live' paid'
  simp only [Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok]
  exact span_gather_loop physical native fresh live' paid' hR hRl hc room fit acc _ _
    (by simp [alloc.vec.Vec.new]) hacc (zeros_length _) (by simpa using bits)

end Lemma.Ir.Execution
