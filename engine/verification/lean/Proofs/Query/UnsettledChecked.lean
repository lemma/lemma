module
public import Proofs.Query.KnownPathsChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}

set_option maxHeartbeats 2000000 in
/-- Look first for an open key. Only a closed key with a supplied value
can reach the second path scan and its shape check. -/
theorem StrictHost.unsettled (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (few : h.cells.val.length + 2 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (supply : ∀ k rv, c.req k = some rv → rv.cost ≤ bound)
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps) {frame : Usize} {Φ : Frame}
    (hf : FrameRep nodes h frame.val Φ) {l : Usize} (hl : NatRep l l.val)
    {D : Definition} {decl : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some decl) :
    W.unsettled (paths.PathBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) (context.SearchBuffer.Blanket host)
      (context.DimensionBuffer.Blanket host) (steps.ApplicationBuffer.Blanket host) h frame l state
      ⦃ r => WorldEnded m live prior _root_.id
        (do let (out,t,g,_) ← W.unsettled Lemma_irEvalPathsPathBuffer knownSlot amountDirect
              Lemma_irEvalContextSearchBuffer Lemma_irEvalContextDimensionBuffer
              Lemma_irEvalStepsApplicationBuffer h frame l ()
            ok (out,t,g)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨pps,I⟩ := A.facts hS
  obtain ⟨⟨out,W1,h1,⟨⟩⟩,call,⟨yes,eq,-⟩,grow,p1,replaceW,inv⟩ :=
    spec_imp_exists (supplies_at hS A (by omega) hf hl)
  dsimp only at eq grow replaceW
  subst out W1
  unfold eval.query.world.World.unsettled
  refine spec_bind (b.supplies width here paid (by omega) room (by omega) items
    (A.penv hS) I hf call) ?_
  rintro ⟨out,t,g,s⟩ ⟨xs,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,_root_.id,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid ax stop rfl
  cases ok_injective same
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases yes with
  | true =>
    simp only [↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | false =>
  refine WorldEnded.after_writes ax paid ?_
  obtain ⟨_,A1⟩ := A.paths hS inv grow
  have hf1 := heapExtends_frame grow.1 hf
  obtain ⟨inst,read,hi⟩ := spec_imp_exists (gv_frame_instance hf1)
  obtain ⟨path,base,hp⟩ := spec_imp_exists (gv_instance_path hi)
  have size := grow.2.2.1
  obtain ⟨⟨key,h2⟩,push,g2,hkey⟩ := spec_imp_exists
    (Apply.path_push_grew (Machine.gvInternAt_of A1.exprs) (s := .Label l)
      (g := .label l.val) grow.2.1 (by omega) hp hl)
  dsimp only at g2 hkey
  obtain ⟨ys,bill,t1,run⟩ := b.collect.single (length := 0)
    (d := .PathPush path (.Label l)) width active pass trivial (by omega)
    (show h1.cells.val.length ≤ bound by omega) push
  have ay := bill.layout (bits := m.bits) (by omega) items
  simp only [Bool.false_eq_true,↓reduceIte,read,base,steps.ApplicationBuffer.Blanket.extend,
    Lemma_irEvalStepsApplicationBuffer.extend,heap.Heap.try_path_push,Std.bind_assoc,
    uncurry,bind_ok,push]
  rcases run with ⟨write,live1,pass1⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [write,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped pass ay stop rfl
  obtain ⟨_,A2⟩ := A1.grew g2
  obtain ⟨o,lookup,property⟩ := spec_imp_exists
    (given_request_lookup g2.2.1 (A2.penv hS).req hkey)
  simp only [write,bind_ok,lookup]
  rcases property with ⟨rfl,-⟩ | ⟨v,rv,rfl,rvrep,req⟩
  · simp only [bind_ok,uncurry,spec_ok]
    exact .granted ay live1 pass1 rfl
  refine WorldEnded.after_writes ay pass ?_
  have more := g2.2.2.1
  have ok2 : h2.cells.val.length < Usize.max := by omega
  obtain ⟨pps2,I2⟩ := A2.facts hS
  have env := A2.penv hS
  rw [← A2.known.core.nodesEq] at env
  refine spec_bind (b.known_paths width live1 pass1 env I2 rvrep
    (supply _ _ req) (by omega) ok2 cells) ?_
  rintro ⟨out,W2,t2⟩ ⟨zs,az,result⟩
  dsimp only at result ⊢
  rcases result with ⟨live2,pass2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped pass1 az stop rfl
  obtain ⟨⟨r,w2,⟨⟩⟩,plain,meaning,-⟩ := spec_imp_exists
    (QueryGraph.known_paths_direct (A2.penv hS) I2 ok2 rvrep)
  rw [plain,bind_ok] at same
  cases ok_injective same
  simp only [plain,uncurry,bind_ok]
  cases out with
  | Err reason =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted az live2 pass2 rfl
  | Ok known =>
  refine WorldEnded.after_writes az pass1 ?_
  obtain ⟨names,_,fit⟩ := meaning
  obtain ⟨src,raw,okShape,hbe,atValue,_,_,inspect,_⟩ :=
    shape_at hS hrep hδ A2 (heapExtends_frame g2.1 hf1) hD hm rvrep req
      (names.rep (M := Memo.ofEntries []) (F := False) _root_.id)
  obtain ⟨_,charge,t3,checked⟩ :=
    inspect.observed b.dimension (.of_fits hrep.1) fit live2 pass2
  simp only [hbe,vec_index_ok atValue,inspect.direct,bind_ok,uncurry]
  rcases checked with ⟨checked,live3,pass3⟩ | ⟨reason,checked,stop⟩
  case inr =>
    simp only [checked,uncurry,bind_ok,WorldId.from_err,spec_ok]
    apply WorldEnded.stopped pass2 charge _ rfl
    rcases stop with ⟨bytes,⟨rfl,failed⟩ | ⟨rfl,failed⟩⟩ <;> exact ⟨bytes,failed⟩
  simp only [checked,uncurry,bind_ok]
  cases okShape with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok,spec_ok]
    exact .granted charge live3 pass3 rfl
  | true =>
    obtain ⟨_,loop,done,rfl,-⟩ := spec_imp_exists (unsettled_loop_spec W2 known)
    simp only [↓reduceIte,loop,uncurry,bind_ok,spec_ok]
    exact .granted charge live3 pass3 rfl

end Lemma.Ir.Execution
