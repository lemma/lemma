module
public import Proofs.Query.WalkRowLoop
public import Proofs.Query.ProjectionMember
public import Proofs.Query.SizeWalkInputs

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {W : eval.query.world.World}
    {h dst : heap.Heap} {i l e : Usize}

/-- Supplied arguments need no key. Otherwise the request lookup uses
    the label appended to this instance's path, including on a cache hit. -/
theorem StrictHost.walk_row_read (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (few : h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {answer : Bool}
    (ordinary : W.try_rows_read Lemma_irEvalStepsApplicationBuffer h i l e () = ok (.Ok answer,dst,())) :
    W.try_rows_read (steps.ApplicationBuffer.Blanket host) h i l e state ⦃ r =>
      WorldEnded m live prior id (ok (.Ok answer,dst)) r ⦄ := by
  unfold eval.query.world.World.try_rows_read at ordinary ⊢
  obtain ⟨arg,read,tail⟩ := (bind_eq_ok ..).mp ordinary
  rw [read,bind_ok]
  dsimp only at tail
  split at tail
  next provided =>
    simp only [provided,↓reduceIte,spec_ok]
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at tail
    rcases tail with ⟨rfl,rfl,-⟩
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  next missing =>
    simp only [missing,Bool.false_eq_true,↓reduceIte]
    obtain ⟨path,base,rest⟩ := (bind_eq_ok ..).mp tail
    simp only [Lemma_irEvalStepsApplicationBuffer.extend,Std.bind_assoc,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch] at rest
    obtain ⟨⟨label,h1⟩,push,after⟩ := (bind_eq_ok ..).mp rest
    obtain ⟨xs,bill,s1,ans⟩ := b.collect.single (length := 0)
      (d := .PathPush path (.Label l)) width here paid trivial (by omega) few push
    have layout := bill.layout cells items
    rcases ans with ⟨write,active,pass⟩ | ⟨reason,write,stop⟩
    case inr =>
      simp [base,steps.ApplicationBuffer.Blanket.extend,eval.heap.Heap.try_path_push,write,
        bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,spec_ok]
      exact WorldEnded.stopped paid layout stop rfl
    simp only [base,steps.ApplicationBuffer.Blanket.extend,eval.heap.Heap.try_path_push,write,
      bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    dsimp only at after
    obtain ⟨o,lookup,found⟩ := (bind_eq_ok ..).mp after
    rw [lookup,bind_ok]
    cases o <;> dsimp only at found ⊢
    case' some rv =>
      obtain ⟨value,get,last⟩ := (bind_eq_ok ..).mp found
      rw [get,bind_ok]
      cases value <;> dsimp only at last ⊢
    all_goals
      first
      | have result := last
        obtain ⟨v,fallback,done⟩ := (bind_eq_ok ..).mp result
        rw [fallback,bind_ok]
        cases ok_injective done
      | obtain ⟨v,fallback,done⟩ := (bind_eq_ok ..).mp found
        rw [fallback,bind_ok]
        cases ok_injective done
      | cases ok_injective last
      rw [spec_ok]
      exact WorldEnded.granted layout active pass rfl

theorem StrictHost.walk_row_place (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (few : h.cells.val.length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {answer : Option outcome.Place}
    (ordinary : W.try_rows_place Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      h i l () = ok (.Ok answer,dst,())) :
    W.try_rows_place (steps.ApplicationBuffer.Blanket host) (eval.cells.FrameBuffer.Blanket host)
      h i l state ⦃ r => WorldEnded m live prior id (ok (.Ok answer,dst)) r ⦄ := by
  unfold eval.query.world.World.try_rows_place at ordinary ⊢
  obtain ⟨d,definition,t⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨o,member,tail⟩ := (bind_eq_ok ..).mp t
  rw [definition,bind_ok,member,bind_ok]
  cases o <;> dsimp only at tail ⊢
  case none =>
    cases ok_injective tail
    rw [spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  case some decl =>
    obtain ⟨⟨r,h1,⟨⟩⟩,call,after⟩ := (bind_eq_ok ..).mp tail
    obtain ⟨grow,useRow,eq⟩ := post_iff.mp
      (Lemma.Size.eval_query_world_World_try_rows_read W h i l decl.expr) _ call
    change r = .Ok useRow at eq
    subst r
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at after
    refine spec_bind (b.walk_row_read width here paid few.le room cells items call) ?_
    rintro ⟨r,h2,next⟩ ⟨xs,a,result⟩
    dsimp only at result ⊢
    rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact WorldEnded.stopped paid a stop rfl
    cases ok_injective same
    cases useRow <;> simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      Bool.false_eq_true,↓reduceIte] at after ⊢
    case false =>
      cases ok_injective after
      rw [spec_ok]
      exact .granted a active pass rfl
    simp only [Lemma_irEvalCellsFrameBuffer.frame,Std.bind_assoc,uncurry,bind_ok] at after
    obtain ⟨⟨fid,out⟩,frame,hout⟩ := (bind_eq_ok ..).mp after
    dsimp only at hout
    cases ok_injective hout
    have size : h1.cells.val.length ≤ bound := by
      have hg : h1.cells.val.length ≤ h.cells.val.length + 1 := grow.size
      omega
    obtain ⟨ys,bill,last,ans⟩ := b.collect.single (length := 0)
      (d := .FrameRoot i (some l)) width active pass trivial (by omega) size frame
    have layout := bill.layout cells items
    rcases ans with ⟨write,done,through⟩ | ⟨reason,write,stop⟩
    · simp only [eval.cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,write,uncurry,
        bind_ok,spec_ok]
      exact WorldEnded.prepend (.granted layout done through rfl) a paid
    · simp [eval.cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,write,uncurry,

        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact WorldEnded.prepend (.stopped pass layout stop rfl) a paid

end Lemma.Ir.Execution
