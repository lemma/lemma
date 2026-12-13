module
public import Proofs.Machine.BytesRaise
public import Proofs.Machine.BytesRawPath
public import Proofs.Bytes.Reads

/-! A factor owns its traversal until a successful return. A pending
member can discard the entire Found vector without pushing anything. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.given

namespace Lemma.Machine.GlobalBytes

abbrev FactorResult := core.result.Result (ReadVec × eval.outcome.Outcome) eval.outcome.Place

def PendingPush (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (label : Usize) (ia : eval.given.InstanceAt) (n : Nat) (r : FactorResult) : Prop :=
  match ia with
  | .Need q => r = core.result.Result.Err q
  | .Found i v => ∃ d member mp hv x, eval.cells.instance_definition h i = ok d ∧
      ctx.member d label = ok (some member) ∧ eval.cells.member_place h i label member.expr = ok (mp,hv) ∧
      MemberPlaceWrite h i label member.expr mp hv ∧ eval.reads.get m mp = ok x ∧
      match x with
      | none => r = core.result.Result.Err mp
      | some o => ∃ w, v.push mp = ok w ∧ r = core.result.Result.Ok (w,o) ∧
          w.val.length = v.val.length+1 ∧ w.val.length ≤ n ∧ GraphRoom w.val.length placeBytes

def FactorWork (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (sup : Sup) (q : Usize) (n : Nat) (r : FactorResult) (hv : eval.heap.Heap) : Prop :=
  ∃ segs cls, SegmentSpace h q segs ∧ segs.val.length = n ∧ classify ctx h q = ok (cls,h) ∧
  match cls with
  | .Wrong => ∃ o, r = core.result.Result.Ok (alloc.vec.Vec.new _,o) ∧ TypeSpace sup.ty ∧ TypeCopy sup.ty ∧
      RaisePath ctx h sup.frame (.Shape sup.ty) o hv
  | .Made => path_read ctx h m q cls = ok (r,hv) ∧ ∃ ia,
      instance_at ctx h m q = ok ia ∧ InstancePath ctx h m q n ia ∧
      match ia.1 with
      | .Need p => hv = ia.2 ∧ r = .Err p
      | .Found i reads => ∃ id, DraftCall ia.2 (.Inst i) id hv ∧ r = .Ok (reads,.Val id)
  | .Pending b l => path_read ctx h m q cls = ok (r,hv) ∧ ∃ ia h1 k,
      instance_at ctx h m b = ok (ia,h1) ∧ InstancePath ctx h m b k (ia,h1) ∧
      k+2 ≤ n ∧ PendingPush ctx h1 m l ia n r

theorem factorWork (H : AmHyps) {ctx h c L m es q s k r hv Φ I l T}
    (env : StepEnvCore ctx h c L m es) (sup : SupRep ctx.program.exprs.nodes.val h s Φ I l T)
    (small : CellsSmall h) (rep : PathRep h (q : Usize).val k)
    (le : k.length ≤ 2^32) (room : h.cells.val.length + 8*(k.length+3) < Usize.max)
    (space : TypeSpace (s : Sup).ty) (cells : h.cells.val.length ≤ visitCells)
    (call : read_factor ctx h m s q = ok (r,hv)) : FactorWork ctx h m s q k.length r hv := by
  have wf := env.2.1.2.2.1
  obtain ⟨segs,-,segments,rel⟩ := spec_imp_exists (segmentSpaceBound wf rep (.inr le))
  obtain ⟨cls,h1,cl,-,-,cr⟩ := H.classify ctx h c L m es q k env rep room
  have eq := H.classifyGrow ctx h c L m es q k env rep small room cls h1 cl
  subst h1
  refine ⟨segs,cls,segments,rel.length_eq,cl,?_⟩
  unfold read_factor at call
  rw [cl,bind_ok] at call
  cases cls with
  | Wrong =>
    simp only [copy_ty_ok,bind_ok] at call
    obtain ⟨⟨o,h2⟩,make,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    obtain ⟨out,last,eq,-,len,sm,post,-⟩ := gvr_wrong H.raise env sup (by omega) small
    simp only [wrong,copy_ty_ok,bind_ok,make,Std.uncurry_apply_pair] at eq
    cases Result.ok_injective eq
    exact ⟨o,rfl,space,typeCopy space,raisePath wf (cells.trans (by decide))
      (visitBytes post sm (by omega)) (Replay.wf_room post) (by intro t eq; cases eq; exact space) make⟩
  | Made =>
    refine ⟨call,?_⟩
    simp only [path_read] at call
    obtain ⟨⟨ia,h2⟩,get,call⟩ := (bind_eq_ok ..).mp call
    have path := instancePath env small (by omega) rep cells le get
    refine ⟨_,get,path,?_⟩
    simp only [Std.uncurry_apply_pair] at call
    cases ia with
    | Need => cases Result.ok_injective call; exact ⟨rfl,rfl⟩
    | Found i reads =>
      obtain ⟨⟨id,last⟩,make,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      obtain ⟨_,_,_,-,-,-,-,count,-⟩ := path
      dsimp only at count
      unfold visitCells at count
      unfold eval.cells.value_inst at make
      refine ⟨id,scalarDraft make (by have := internUpper make; omega) ?_,rfl⟩
      intro before c placed step
      cases Result.ok_injective step
      rfl
  | Pending b l =>
    obtain ⟨pre,label,j,rest,prefixRep,-,split,-⟩ := cr
    have short : pre.length + 2 ≤ k.length := by simp [split,Nat.add_assoc]
    refine ⟨call,?_⟩
    simp only [path_read] at call
    obtain ⟨⟨ia,h2⟩,get,call⟩ := (bind_eq_ok ..).mp call
    have path := instancePath env small (by omega) prefixRep cells (by omega) get
    refine ⟨ia,h2,pre.length,get,path,short,?_⟩
    obtain ⟨_,_,_,-,-,-,-,count,found⟩ := path
    dsimp only at count
    simp only [Std.uncurry_apply_pair] at call
    cases ia with
    | Need => cases Result.ok_injective call; rfl
    | Found i v =>
      obtain ⟨d,defn,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨(⟨⟩|⟨member⟩),mem,call⟩ := (bind_eq_ok ..).mp call
      · simp at call
      obtain ⟨arg,-,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨⟩,-,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨mp,h3⟩,make,call⟩ := (bind_eq_ok ..).mp call
      simp only [Std.uncurry_apply_pair] at call
      obtain ⟨opt,lookup,call⟩ := (bind_eq_ok ..).mp call
      refine ⟨d,member,mp,h3,opt,defn,mem,make,
        memberPlaceWrite make (by have := memberBound make; unfold visitCells at count; omega),lookup,?_⟩
      cases opt with
      | none => cases Result.ok_injective call; rfl
      | some o =>
        obtain ⟨w,push,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        have prev : v.val.length ≤ pre.length := found.1
        have len : w.val.length = v.val.length+1 := by simp [Replay.vec_push_ok_val push]
        exact ⟨w,push,rfl,len,by omega,requestRoom (by omega) (by decide)⟩

end Lemma.Machine.GlobalBytes
