module
public import Proofs.Query.NamedByChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure PathsSpec

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {W W' : eval.query.world.World} {h h' : heap.Heap} {l : Usize} {answer : Bool}

set_option maxHeartbeats 1000000 in
/-- The path cache is populated before checking whether the member can be
supplied. Sealed and absent sites need no heap extension. -/
theorem StrictHost.key_open (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (few : h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (env : PathsSpec.PEnv nodes W.ctx h c) {pps : List Usize} (inv : PathsInv W.ctx h c W.paths pps)
    {inst : Usize} {J : Instance} (rep : InstanceRep nodes h inst.val J)
    (ordinary : W.key_open Lemma_irEvalPathsPathBuffer Lemma_irEvalStepsApplicationBuffer
      h inst l () = ok (.Ok answer,W',h',())) :
    W.key_open (paths.PathBuffer.Blanket host) (steps.ApplicationBuffer.Blanket host)
      h inst l state ⦃ r => WorldEnded m live prior id (ok (.Ok answer,W',h'))
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold eval.query.world.World.key_open at ordinary ⊢
  obtain ⟨path,base,hp⟩ := spec_imp_exists (gv_instance_path rep)
  rw [base,bind_ok] at ordinary ⊢
  refine spec_bind (read_path_spec (cachePaths b prior bound) few
    (state := state) ⟨[],.empty,by simpa using here,by simpa using paid⟩ env inv path J.path hp) ?_
  rintro ⟨result,updated,next⟩ post
  dsimp only at post ⊢
  cases result with
  | Err reason =>
    obtain ⟨xs,charge,stop⟩ := post
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid (charge.layout le_rfl cells) stop rfl
  | Ok fact =>
  obtain ⟨⟨xs,charge,active,grants⟩,read,_⟩ := post
  have layout := charge.layout le_rfl cells
  simp only [read,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
  cases site : fact.site with
  | none =>
    rw [site] at ordinary
    cases ok_injective ordinary
    rw [spec_ok]; exact WorldEnded.granted layout active grants rfl
  | some d =>
  rw [site] at ordinary
  dsimp only at ordinary ⊢
  obtain ⟨may,test,rest⟩ := (bind_eq_ok ..).mp ordinary
  rw [test,bind_ok]
  cases may with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at rest ⊢
    cases ok_injective rest
    rw [spec_ok]; exact WorldEnded.granted layout active grants rfl
  | true =>
  simp only [↓reduceIte] at rest ⊢
  obtain ⟨sealed,sealedAt,tail⟩ := (bind_eq_ok ..).mp rest
  rw [sealedAt,bind_ok]
  cases sealed with
  | true =>
    simp only [↓reduceIte] at tail ⊢
    cases ok_injective tail
    rw [spec_ok]; exact WorldEnded.granted layout active grants rfl
  | false =>
  simp only [Bool.false_eq_true,↓reduceIte,Lemma_irEvalStepsApplicationBuffer.extend,
    steps.ApplicationBuffer.Blanket.extend,heap.Heap.try_path_push,Std.bind_assoc,
    uncurry,bind_ok] at tail ⊢
  obtain ⟨⟨key,dst⟩,push,after⟩ := (bind_eq_ok ..).mp tail
  obtain ⟨ys,bill,t,run⟩ := b.collect.single (length := 0)
    (d := .PathPush path (.Label l)) width active grants trivial (by omega) few push
  have fit := bill.layout (by omega) items (bits := m.bits)
  refine WorldEnded.after_writes layout paid ?_
  rcases run with ⟨write,alive,pass⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [write,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped grants fit stop rfl
  simp only [write,bind_ok]
  dsimp only at after
  obtain ⟨missing,check,ending⟩ := (bind_eq_ok ..).mp after
  rw [check,bind_ok]
  cases missing <;> cases zero : fact.zero <;>
    simp only [zero,Bool.false_eq_true,↓reduceIte] at ending ⊢
  all_goals first
    | cases ok_injective ending; rw [spec_ok]; exact WorldEnded.granted fit alive pass rfl
    | obtain ⟨o,lookup,done⟩ := (bind_eq_ok ..).mp ending
      rw [lookup,bind_ok]
      cases ok_injective done
      rw [spec_ok]; exact WorldEnded.granted fit alive pass rfl

/-- The accepting world inspects the argument and member without allocation.
Only widening can extend the path cache. -/
theorem StrictHost.supplies (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (few : h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (env : PathsSpec.PEnv nodes W.ctx h c) {pps : List Usize} (inv : PathsInv W.ctx h c W.paths pps)
    {frame : Usize} {Φ : Frame} (rep : FrameRep nodes h frame.val Φ)
    (ordinary : W.try_supplies Lemma_irEvalPathsPathBuffer Lemma_irEvalStepsApplicationBuffer
      h frame l () = ok (.Ok answer,W',h',())) :
    W.try_supplies (paths.PathBuffer.Blanket host) (steps.ApplicationBuffer.Blanket host)
      h frame l state ⦃ r => WorldEnded m live prior id (ok (.Ok answer,W',h'))
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨inst,read,hi⟩ := spec_imp_exists (gv_frame_instance rep)
  unfold eval.query.world.World.try_supplies at ordinary ⊢
  cases kind : W.kind <;> simp only [read,bind_ok,kind] at ordinary ⊢
  · exact b.key_open width here paid few room cells items env inv hi ordinary
  obtain ⟨arg,lookup,rest⟩ := (bind_eq_ok ..).mp ordinary
  rw [lookup,bind_ok]
  cases arg with
  | some value =>
    simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at rest ⊢
    cases ok_injective rest
    rw [spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | none =>
    simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte] at rest ⊢
    obtain ⟨d,getDef,tail⟩ := (bind_eq_ok ..).mp rest
    obtain ⟨yes,may,result⟩ := (bind_eq_ok ..).mp tail
    cases ok_injective result
    rw [getDef,bind_ok,may,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl

end Lemma.Ir.Execution
