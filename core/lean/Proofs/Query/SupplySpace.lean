module
public import Proofs.Machine.BytesPathStores
public import Proofs.Query.RustWorldGlobalReq
public import Proofs.Query.SegmentSpace

/-! The two calls of supplies in a free given and the call on a closure
visit normalize independently. The widening arm can copy the path again. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link.QueryCanon

def Normalized (h : eval.heap.Heap) (root one : Usize) (h1 : eval.heap.Heap) : Prop :=
  eval.query.canon.zero_to_one h root = ok (one,h1) ∧
  ∃ raw out, SegmentSpace h root raw ∧ eval.query.canon.zero_to_one_loop raw 0#usize = ok out ∧
    out.val.length = raw.val.length ∧ Machine.GraphRoom out.val.length 16 ∧
    Machine.GlobalBytes.PathBuilt h out.deref one h1

theorem normalized {nodes h k one h1} {root : Usize} (wf : WfHeap nodes h) (hp : PathRep h root.val k)
    (bound : h.cells.val.length ≤ 2^55)
    (final : h1.cells.val.length ≤ 2^55)
    (call : eval.query.canon.zero_to_one h root = ok (one,h1)) : Normalized h root one h1 := by
  obtain ⟨v,read,space,rep⟩ := spec_imp_exists (segmentSpace wf hp bound)
  obtain ⟨out,run,after⟩ := spec_imp_exists (QueryCanon.zero_to_one_segments v k rep)
  have length : out.val.length = v.val.length := by simpa [rep.length_eq] using after.length_eq
  refine ⟨call,v,out,space,run,length,length.symm ▸ space.2.choose_spec.2.2.2,?_⟩
  unfold eval.query.canon.zero_to_one at call
  rw [read,bind_ok,run,bind_ok] at call
  exact Machine.GlobalBytes.pathBuilt call final

abbrev SupplyAnswer := Bool × eval.query.world.World × eval.heap.Heap

def PathCopies (h : eval.heap.Heap) : Prop :=
  ∀ (id : Usize) k, PathRep h id.val k → ∃ v, SegmentSpace h id v

theorem pathCopies {nodes h} (wf : WfHeap nodes h) (bound : h.cells.val.length ≤ 2^55) :
    PathCopies h := by
  intro id k path
  obtain ⟨v,-,space,-⟩ := spec_imp_exists (segmentSpace wf path bound)
  exact ⟨v,space⟩

def SupplySpace (W : eval.query.world.World) (h : eval.heap.Heap) (frame l : Usize)
    (q : SupplyAnswer) : Prop :=
  W.supplies h frame l = ok q ∧
  ∃ i path one h1 key h2 b segs site,
    eval.cells.frame_instance h frame = ok i ∧ eval.cells.instance_path h i = ok path ∧
    Normalized h path one h1 ∧ Machine.GlobalBytes.PathWrite h1 one (.Label l) key h2 ∧
    eval.intake.key_of_member W.ctx h2 key = ok (b,h2) ∧ SegmentSpace h2 key segs ∧
    SegmentSpace h2 one site ∧ PathCopies h2 ∧
    (b = true → W.kind = .Widening → ∃ d k v, W.ctx.site h2 one = ok d ∧
      Machine.GlobalBytes.PathWrite h2 path (.Label l) k q.2.2 ∧ SegmentSpace q.2.2 path v)

theorem supplySpace {nodes : List ir.program.Node} (hwe : WfExprs nodes) {w : World}
    {W : eval.query.world.World} {h : eval.heap.Heap}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (wf : WfHeap nodes h)
    {frame l : Usize} {Φ : Frame} (hf : FrameRep nodes h frame.val Φ) (hl : l.val < nameLimit)
    (room : 2 * h.cells.val.length + 6 ≤ Usize.max) {q : SupplyAnswer}
    (call : W.supplies h frame l = ok q) (cap : q.2.2.cells.val.length ≤ 2^55) :
    SupplySpace W h frame l q := by
  obtain ⟨i,fi,hi⟩ := spec_imp_exists (gv_frame_instance hf)
  obtain ⟨path,ip,hp⟩ := spec_imp_exists (gv_instance_path hi)
  have size := lt_of_le_of_lt (pathRep_length_le wf hp) hp.lt
  obtain ⟨one,h1,norm,g1,ho,c1,-⟩ := zero_to_one_step h wf path _ hp (by omega)
  obtain ⟨key,h2,push,g2,hk⟩ := path_push_step (s := .Label l) (g := .label l.val) hwe
    g1.2.1 (by omega) ho ⟨rfl,hl⟩
  obtain ⟨⟨b,h3⟩,test,eq,-⟩ := spec_imp_exists (Encode.key_of_member_agree W.ctx h2 g2.2.1 key _ hca hk)
  change h3 = h2 at eq
  subst h3
  have hp2 := gv_pathRep_ext (heapExtends_trans g1.1 g2.1) hp
  have ho2 := gv_pathRep_ext g2.1 ho
  have len := path_push_len (s := .Label l) (g := .label l.val) hwe g1.2.1 (by omega) ho ⟨rfl,hl⟩ push
  have rest : HeapExtends h2 q.2.2 ∧ (b = true → W.kind = .Widening → ∃ d k v,
      W.ctx.site h2 one = ok d ∧ Machine.GlobalBytes.PathWrite h2 path (.Label l) k q.2.2 ∧
      SegmentSpace q.2.2 path v) := by
    unfold eval.query.world.World.supplies at call
    rw [fi, bind_ok,ip,bind_ok,norm,bind_ok] at call
    simp only [uncurry_apply_pair,push,bind_ok,test] at call
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      cases Result.ok_injective call
      exact ⟨heapExtends_refl _,by simp⟩
    | true =>
      simp only [↓reduceIte] at call
      cases kind : W.kind with
      | Accepting =>
        rw [kind] at call
        cases Result.ok_injective call
        exact ⟨heapExtends_refl _,by simp⟩
      | Widening =>
        simp only [kind] at call
        obtain ⟨d,site,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨fallback,-,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨k,h4,push4,g4,-⟩ := path_push_step (s := .Label l) (g := .label l.val) hwe
          g2.2.1 (by omega) hp2 ⟨rfl,hl⟩
        rw [push4,bind_ok] at call
        have eq4 : q.2.2 = h4 := by
          simp only [uncurry_apply_pair] at call
          split at call
          · obtain ⟨zero,-,call⟩ := (bind_eq_ok ..).mp call
            split at call
            · cases Result.ok_injective call; rfl
            obtain ⟨found,-,call⟩ := (bind_eq_ok ..).mp call
            cases Result.ok_injective call; rfl
          · cases Result.ok_injective call; rfl
        rw [eq4] at cap ⊢
        obtain ⟨v,space⟩ := pathCopies g4.2.1 cap path _ (gv_pathRep_ext g4.1 hp2)
        exact ⟨g4.1,fun _ _ => ⟨d,k,v,site,Machine.GlobalBytes.pathStore push4 cap,space⟩⟩
  have bound := rest.1.1.length_le.trans cap
  have copies := pathCopies g2.2.1 bound
  obtain ⟨segs,sk⟩ := copies key _ hk
  obtain ⟨site,so⟩ := copies one _ ho2
  exact ⟨call,i,path,one,h1,key,h2,b,segs,site,fi,ip,
    normalized wf hp ((heapExtends_trans g1.1 g2.1).1.length_le.trans bound)
      (g2.1.1.length_le.trans bound) norm,
    Machine.GlobalBytes.pathStore push bound,test,sk,so,copies,rest.2⟩

end Lemma.Link.QueryWorld
