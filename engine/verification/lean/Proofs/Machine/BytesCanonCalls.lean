module
public import Proofs.Query.KeyChildren
public import Proofs.Query.RustWorldGlobalSteps

/-! Exact handoff from the global child batch to canonicalization.
A failed canonical_child has no canonical_ids call. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Link.QueryWorld Lemma.eval.query.world Lemma.eval.query.table

namespace Lemma.Machine.GlobalBytes

abbrev CanonCursor := WTup (eval.heap.Heap × GlobalWalk × Globals × Option eval.outcome.Place × Usize)
abbrev CanonEnd := WTup (eval.heap.Heap × GlobalWalk × Globals × Option eval.outcome.Place)

def canonBody (k path : Usize) (children : Slice Reached) (z : CanonCursor) :=
  let (p,a,t,r,b,i,j,pt,v,w,b1,c,d,e,f,g,x,y,rn,dt,q,gs,h,gw,out,need,u) := z
  eval.query.world.World.global_steps_loop.body k path children p a t r b i j pt v w b1 c d e f g x y rn dt
    q gs h gw out need u

def CanonCalls (path : Usize) (children : Slice Reached) (z : CanonCursor)
    (step : ControlFlow CanonCursor CanonEnd) : Prop :=
  ∃ W h gw out need i, z = gtup W h gw out need i ∧
  ((need.isSome ∨ ¬ i < children.len) ∧ step = .done (gdone W h gw out need) ∨
    ∃ x r V hv, children.val[i.val]? = some x ∧
      W.canonical_child h path x.«instance» = ok (r,V,hv) ∧
      match r with
      | .Err p => ∃ j, step = .cont (gtup V hv gw out (some p) j)
      | .Ok _ => ∃ ids Y, V.canonical_ids x.reads = ok (ids,Y))

theorem canonCalls {k path children z step} (call : canonBody k path children z = ok step) :
    CanonCalls path children z step := by
  obtain ⟨p,a,t,r,b,i,j,pt,v,w,b1,c,d,e,f,g,x,y,rn,dt,q,gs,h,gw,out,need,u⟩ := z
  let W : eval.query.world.World :=
    ⟨⟨p,a,t,r⟩,b,i,j,pt,v,w,b1,c,d,e,f,g,x,y,rn,dt,q,gs⟩
  refine ⟨W,h,gw,out,need,u,rfl,?_⟩
  simp only [canonBody,eval.query.world.World.global_steps_loop.body] at call
  cases need with
  | some p =>
    simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at call
    exact .inl ⟨.inl rfl,(Result.ok_injective call).symm⟩
  | none =>
    simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte] at call
    split at call
    · rename_i lt
      have le : u.val < children.val.length := by simpa using lt
      obtain ⟨ch,slot⟩ : ∃ ch, children.val[u.val]? = some ch := ⟨_,List.getElem?_eq_getElem le⟩
      rw [slice_index_ok slot,bind_ok] at call
      obtain ⟨⟨res,V,hv⟩,child,call⟩ := (bind_eq_ok ..).mp call
      refine .inr ⟨ch,res,V,hv,slot,child,?_⟩
      obtain ⟨⟨Y,hy,gw',out',demand⟩,branch,call⟩ := (bind_eq_ok ..).mp call
      cases res with
      | Err e =>
        cases Result.ok_injective branch
        obtain ⟨next,-,call⟩ := (bind_eq_ok ..).mp call
        exact ⟨next,(Result.ok_injective call).symm⟩
      | Ok pair =>
        obtain ⟨ci,edge⟩ := pair
        obtain ⟨⟨X,hx,gw2,out2⟩,edgeCall,branch⟩ := (bind_eq_ok ..).mp branch
        obtain ⟨o,-,branch⟩ := (bind_eq_ok ..).mp branch
        obtain ⟨⟨insts,idx,n⟩,-,branch⟩ := (bind_eq_ok ..).mp branch
        obtain ⟨⟨ids,Z⟩,copy,-⟩ := (bind_eq_ok ..).mp branch
        have same : X = V := by
          cases edge with
          | none => cases Result.ok_injective edgeCall; rfl
          | some e =>
            obtain ⟨⟨b,t⟩,-,edgeCall⟩ := (bind_eq_ok ..).mp edgeCall
            obtain ⟨g,-,edgeCall⟩ := (bind_eq_ok ..).mp edgeCall
            cases Result.ok_injective edgeCall
            rfl
        subst X
        exact ⟨ids,Z,copy⟩
    · rename_i endStep
      exact .inl ⟨.inr endStep,(Result.ok_injective call).symm⟩

theorem okHistory {S T : Type} {body : S → Result (ControlFlow S T)}
    {work : S → ControlFlow S T → Prop} {s t} (run : loop body s = ok t)
    (charge : ∀ z r, body z = ok r → work z r) : History body work s t := by
  refine QueryCanon.loop_ok_inv (fun z => ∀ y, History body work z y → History body work s y)
    (History body work s) ?_ (fun _ path => path) run
  intro z pre r eq
  cases r with
  | cont u => exact fun y rest => pre y (.more eq (charge _ _ eq) rest)
  | done y => exact pre y (.stop eq (charge _ _ eq))

def CanonPath (W : eval.query.world.World) (h : eval.heap.Heap) (k path : Usize)
    (children : Slice Reached) (gw : GlobalWalk) (out : Globals)
    (result : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      GlobalWalk × Globals) : Prop :=
  History (canonBody k path children) (CanonCalls path children) (gtup W h gw out none 0#usize)
    (gdone result.2.1 result.2.2.1 result.2.2.2.1 result.2.2.2.2
      (match result.1 with | .Ok _ => none | .Err e => some e))

theorem canonPath {W : eval.query.world.World} {h k path children gw out result}
    (call : W.global_steps h k path children gw out = ok result) :
    CanonPath W h k path children gw out result := by
  unfold eval.query.world.World.global_steps at call
  obtain ⟨⟨p,a,t,r,b,i,j,pt,v,w,b1,c,d,e,f,g,x,y,rn,dt,q,gs,h1,gw1,out1,need⟩,run,call⟩ :=
    (bind_eq_ok ..).mp call
  unfold eval.query.world.World.global_steps_loop at run
  cases need <;> cases Result.ok_injective call <;>
    exact okHistory run (fun _ _ eq => canonCalls (k := k) eq)

end Lemma.Machine.GlobalBytes
