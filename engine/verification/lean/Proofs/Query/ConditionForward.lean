module
public import Proofs.Query.ConditionMemo

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks Lemma.Link.Lists

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root p : outcome.Place} {π : Place}
  {M : Type} {host : storage.Storage M} {state : M}
  {Φ : Frame} {e : Expr} {reads : List Place} {result : Outcome} {n : Nat}

def Forwarded (nodes : List ir.program.Node) (h : heap.Heap) (ρ : Place) (rs : List Place)
    (out : Option outcome.Place) : Prop :=
  match out with
  | none => ConditionAt.forwards ρ = false ∨ rs = []
  | some q => ConditionAt.forwards ρ = true ∧ ∃ x, rs = [x] ∧ PlaceRep nodes h q x

theorem pending {t : Usize} {τ : Thunk} {nodes : List ir.program.Node} {ρ : Place}
    (thunk : ThunkRep nodes h t.val τ) (forward : ConditionAt.forwards ρ = true)
    (shape : reads = match τ with | .pending x Ψ => [⟨Ψ,x⟩] | .ready _ => []) :
    query.machine.pending_place h t ⦃ r => Forwarded nodes h ρ reads r ⦄ := by
  refine spec_mono (RequiredLoop.pending_place_spec thunk) ?_
  intro o rep
  cases τ with
  | ready v =>
    change o = none at rep
    subst o
    exact .inr shape
  | pending x Ψ =>
    obtain ⟨p,rfl,hp⟩ := rep
    exact ⟨forward,_,shape,hp⟩

theorem argument {inst u : Usize} {l : Nat} {fb : Option Expr}
    (get : es[n]? = some ⟨⟨Φ,.given l fb⟩,result,reads⟩)
    (input : QueryInputs ctx h c memo es root π)
    (hinst : InstanceRep ctx.program.exprs.nodes.val h inst.val Φ.instance)
    (label : NatRep u l) :
    (do let o ← cells.instance_argument h inst u
        match o with
        | some t => query.machine.pending_place h t
        | none => ok none) ⦃ r =>
      Forwarded ctx.program.exprs.nodes.val h ⟨Φ,.given l fb⟩ reads r ⦄ := by
  obtain ⟨o,arg,found⟩ := spec_imp_exists (gv_instance_argument hinst u)
  rw [label.1] at found
  rw [arg,bind_ok]
  cases o with
  | none =>
    simp [Forwarded,ConditionAt.forwards,found]
  | some t =>
    obtain ⟨τ,binding,ht⟩ := found
    refine pending ht (by simp [ConditionAt.forwards,binding]) ?_
    have step := input.total.1.2 n _ get
    cases step with
    | givenBound hit force =>
      rw [binding] at hit
      cases hit
      cases force <;> rfl
    | givenSupplied h | givenFallback h | givenPresent h => simp [binding] at h

/-- All forwarding reads resolve a frame already interned by total. -/
def MemberReads (buf : cells.FrameBuffer M) (state : M) : Prop :=
  ∀ {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
    {c : Ctx} {es : List Entry} {start : outcome.Place} {π : Place},
    QueryInputs ctx h c memo es start π →
    ∀ {inst label : Usize} {l : Nat} {I : Instance} {D : Definition} {md : MemberDecl},
    InstanceRep ctx.program.exprs.nodes.val h inst.val I → NatRep label l →
    c.prog.definitions[I.definition]? = some D → D.member l = some md →
    HasEntry es ⟨I.frame l,md.expr⟩ →
    ∃ q, PlaceRep ctx.program.exprs.nodes.val h q ⟨I.frame l,md.expr⟩ ∧
      member buf ctx h inst label state = ok (.Ok q,h,state)

theorem MemberReads.checked (host : storage.Storage M) (state : M) :
    MemberReads (cells.FrameBuffer.Blanket host) state := by
  intro ctx h memo c es start π input inst label l I D md stored spelling hd hm inside
  exact named input stored spelling hd hm inside host state

theorem MemberReads.direct :
    MemberReads plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer () := by
  intro ctx h memo c es start π input inst label l I D md stored spelling hd hm inside
  -- Even a host on which neither allocation operation can execute suffices for this hit.
  let unavailable : storage.Storage Unit :=
    ⟨fun _ _ _ => .fail .panic, fun _ _ _ => .fail .panic⟩
  obtain ⟨q,rep,_,direct⟩ := named_both input stored spelling hd hm inside unavailable ()
  exact ⟨q,rep,direct⟩

set_option maxHeartbeats 650000 in
theorem next (input : QueryInputs ctx h c memo es root π)
    (get : es[n]? = some ⟨⟨Φ,e⟩,result,reads⟩)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,e⟩)
    {buf : cells.FrameBuffer M} (readable : MemberReads buf state) :
    ∃ r, forwarding buf ctx h p state = ok (.Ok r,h,state) ∧
      Forwarded ctx.program.exprs.nodes.val h ⟨Φ,e⟩ reads r := by
  obtain ⟨scope,expr⟩ := place
  dsimp only at scope expr
  obtain ⟨inst,read,hinst⟩ := spec_imp_exists (gv_frame_instance scope)
  have step := input.total.1.2 n _ get
  unfold forwarding
  rw [read,bind_ok]
  cases expr with
  | @«name» _ u _ form label =>
    cases step with
    | «name» hd hm hit =>
      obtain ⟨j,a,_,ha,eq⟩ := read_earlier input.total.1 get (List.mem_singleton_self _)
      obtain ⟨q,hq,call⟩ := readable input hinst label hd hm
        ⟨a,List.mem_of_getElem? ha,eq⟩
      exact ⟨some q,by simp only [vec_index_ok form,bind_ok,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],rfl,_,rfl,hq⟩
  | @binder _ u k form index =>
    cases step with
    | binder hit force =>
      have inside := (List.getElem?_eq_some_iff.mp hit).1
      obtain ⟨t,run,τ,found,thunk⟩ := s1_frame_binder_some h input.wf.2.2.1 scope u (by rwa [index.1])
      rw [index.1,hit] at found
      cases found
      obtain ⟨r,call,post⟩ := spec_imp_exists (pending (ρ := ⟨Φ,.binder k⟩)
        (reads := reads) thunk rfl (by cases force <;> rfl))
      exact ⟨r,by simp only [vec_index_ok form,bind_ok,run,call],post⟩
  | @givenNone _ u _ form label | @givenSome _ u _ _ _ form label _ =>
    obtain ⟨r,call,post⟩ := spec_imp_exists (argument get input hinst label)
    obtain ⟨o,arg,_⟩ := spec_imp_exists (gv_instance_argument hinst u)
    simp only [arg,bind_ok] at call
    refine ⟨r,?_,post⟩
    simp only [vec_index_ok form,bind_ok,arg]
    cases o with
    | none => simp only [ok.injEq] at call; subst r; rfl
    | some t =>
      change query.machine.pending_place h t = ok r at call
      simp only [call,bind_ok]
  | _ =>
    refine ⟨none,?_,.inl rfl⟩
    rw [vec_index_ok (by assumption),bind_ok]
end Lemma.Ir.Execution.Conditions
