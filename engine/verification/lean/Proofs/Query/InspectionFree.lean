module
public import Proofs.Query.InspectionGiven
public import Proofs.Machine.PlaceRoom

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval query.inspection QueryRequired InspectionScan InspectionMarks Lemma.Link.Lists

variable {memo : outcome.Memo} {nodes : List ir.program.Node} {c : Ctx} {es : List Entry}
    {bound n : Nat} {keys : Set Key} {scan dst : query.inspection.Scan} {h out : heap.Heap} {e : Entry}

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}

open plan.occurrences.Direct.Insts

variable {host : storage.Storage M} {ctx : eval.context.Ctx} {p : outcome.Place}
    {Φ : Frame} {x : Expr} {reads : List Place} {result : Outcome}

variable {l : Nat} {fb : Option Expr} {t inst u : Usize} {actual : Option Usize}

open QueryTable

variable {word entry : Usize}

theorem insert_given {path : Usize}
    (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,.given l none⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (scope : cells.frame_instance h p.frame = ok inst)
    (form : ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given u none))
    (arg : cells.instance_argument h inst u = ok none)
    (free : Φ.instance.argument l = none)
    (pathCall : cells.instance_path h inst = ok path)
    (base : PathRep h path.val Φ.instance.path) (decl : NatRep u l)
    (here : live state prior) (pass : Passed m prior)
    (merge : MergeHost host m live word entry) (runtime : StrictHost host m live)
    (width : m.bits = Usize.numBits) (room : bound + 1 ≤ Usize.max)
    (layout : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1)) :
    Progress host m live prior state ctx memo p scan h c es bound keys n := by
  obtain ⟨len,wf,rep,s,credit,front,meaning⟩ := ready
  have onEntry := (front.marked n _ (by omega) get).mp active
  have space := (credit.turn get).1 onEntry
  obtain ⟨xs,ax,mid,step⟩ := merge.inspection_leaf runtime width here pass wf exprs front.keys
    base decl (by omega) room layout items
  have lim : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
  have le : 2 ^ (m.bits - 1) ≤ 2 ^ m.bits := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨r,check,status⟩ := spec_imp_exists (Lemma.Machine.room_spec (alloc.vec.Vec.len h.cells))
  have okSpace : r = .Ok () := by
    cases r with
    | Ok => rfl
    | Err =>
      simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at status
      omega
  subst r
  unfold Progress Scan.visit
  simp only [scope,arg,vec_index_ok form,bind_ok,core.option.Option.is_none,
    Option.isNone_none,↓reduceIte,check,core.result.Result.Insts.CoreOpsTry.branch,pathCall,Lemma_irEvalStepsApplicationBuffer.extend,
    steps.ApplicationBuffer.Blanket.extend,Std.bind_assoc,uncurry]
  rcases step with ⟨i,out,run,push,grew,_,_,ys,ay,next,added⟩ | ⟨reason,run,denied⟩
  case inr =>
    simp only [run,bind_ok,WorldId.from_err]
    exact ⟨xs,ax,scan,h,mid,.inr ⟨reason,rfl,denied⟩⟩
  simp only [run,push,bind_ok]
  rcases added with ⟨hit,dst,write,alive,passing,direct,stores⟩ | ⟨reason,dst,write,denied⟩
  case inr =>
    simp only [write,uncurry,bind_ok,WorldId.from_err]
    exact ⟨xs ++ ys,ax.append ay,_,out,next,.inr ⟨reason,rfl,by simpa using denied⟩⟩
  simp only [write,direct_insert_id,direct,uncurry,bind_ok]
  refine ⟨xs ++ ys,ax.append ay,{scan with keys := dst},out,next,.inl
    ⟨rfl,by simpa using alive,by simpa using passing,?_,rfl⟩⟩
  have growth := grew.2.2.1
  refine ⟨by omega,grew.2.1,heapExtends_memo grew.1 rep,_,
      (credit.turn get).2 _ (by omega) (fun off => (off onEntry).elim),
    front.advance answer get active rfl ?_ ?_,fun k => (meaning k).trans (visit_owes _ _).symm⟩
  · intro j a _
    exact (or_iff_left (no_given_edge free c.prog a.place)).symm
  · convert stores using 1
    ext k
    simp [Leaf,free,Frame.keyOf,or_comm,eq_comm]

theorem given (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,.given l fb⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,.given l fb⟩)
    (here : live state prior) (pass : Passed m prior)
    (merge : MergeHost host m live word entry) (runtime : StrictHost host m live)
    (width : m.bits = Usize.numBits) (room : bound + 1 ≤ Usize.max)
    (layout : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1)) :
    Progress host m live prior state ctx memo p scan h c es bound keys n := by
  obtain ⟨scope,expr⟩ := place
  dsimp only at scope expr
  obtain ⟨inst,read,hinst⟩ := spec_imp_exists (gv_frame_instance scope)
  cases expr with
  | @givenNone _ u _ form label =>
    obtain ⟨o,arg,found⟩ := spec_imp_exists (gv_instance_argument hinst u)
    rw [label.1] at found
    cases o with
    | some t =>
      obtain ⟨τ,binding,ht⟩ := found
      exact MarkOnly.progress here pass (supplied_argument ready answer get active exprs read form arg binding ht)
    | none =>
      obtain ⟨path,call,base⟩ := spec_imp_exists (gv_instance_path hinst)
      exact insert_given ready answer get active exprs read form arg found call base label
        here pass merge runtime width room layout items
  | @givenSome _ u _ _ _ form label _ =>
    obtain ⟨o,arg,found⟩ := spec_imp_exists (gv_instance_argument hinst u)
    rw [label.1] at found
    cases o with
    | some t =>
      obtain ⟨τ,binding,ht⟩ := found
      exact MarkOnly.progress here pass (supplied_argument ready answer get active exprs read form arg binding ht)
    | none => exact MarkOnly.progress here pass (fallback ready answer get active read form arg found)

end Lemma.Ir.Execution.Inspection
