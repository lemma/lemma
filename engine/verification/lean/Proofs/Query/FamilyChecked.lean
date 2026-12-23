module
public import Proofs.Query.WalkRowLoop
public import Proofs.Query.ProjectionMember
public import Proofs.Query.DecisionWrites
public import Proofs.Query.WalkRowStep
public import Proofs.Query.DecisionSet
public import Proofs.Query.WorldStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {W : eval.query.world.World}
    {h dst : heap.Heap} {i l e : Usize}

theorem StrictHost.family_rows (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (few : h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {pi : eval.outcome.Place} {answer : Bool}
    (ordinary : W.rows_given Lemma_irEvalStepsApplicationBuffer h pi () = ok (.Ok answer,dst,())) :
    W.rows_given (steps.ApplicationBuffer.Blanket host) h pi state ⦃ r =>
      WorldEnded m live prior id (ok (.Ok answer,dst)) r ⦄ := by
  unfold eval.query.world.World.rows_given at ordinary ⊢
  have unchanged : ok (.Ok false,h,()) = (ok (.Ok answer,dst,()) :
      Result (core.result.Result Bool storage.Stop × heap.Heap × Unit)) →
      ok (.Ok false,h,state) ⦃ r => WorldEnded m live prior id (ok (.Ok answer,dst)) r ⦄ := by
    intro eq
    cases ok_injective eq
    rw [spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  obtain ⟨node,read,tail⟩ := (bind_eq_ok ..).mp ordinary
  rw [read,bind_ok]
  cases node <;> try exact unchanged tail
  rename_i l fb
  dsimp only at tail ⊢
  obtain ⟨inst,frame,rest⟩ := (bind_eq_ok ..).mp tail
  obtain ⟨arg,argument,tail⟩ := (bind_eq_ok ..).mp rest
  rw [frame,bind_ok,argument,bind_ok]
  split at tail
  next provided =>
    simp only [provided,↓reduceIte]
    exact unchanged tail
  next missing =>
    simp only [missing,Bool.false_eq_true,↓reduceIte]
    obtain ⟨d,definition,rest⟩ := (bind_eq_ok ..).mp tail
    obtain ⟨mem,member,tail⟩ := (bind_eq_ok ..).mp rest
    rw [definition,bind_ok,member,bind_ok]
    cases mem with
    | none => exact unchanged tail
    | some mem =>
      dsimp only at tail ⊢
      obtain ⟨row,ty,tail⟩ := (bind_eq_ok ..).mp tail
      rw [ty,bind_ok]
      split at tail
      next scalar =>
        simp only [scalar,↓reduceIte]
        exact unchanged tail
      next rows =>
        simp only [rows,Bool.false_eq_true,↓reduceIte]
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
          first | cases ok_injective last | cases ok_injective found
          rw [spec_ok]
          exact WorldEnded.granted layout active pass rfl

/-- The extra family of a top record uses the same reservation history as
    its path lookup. A refused insertion leaves the partial set unpublished. -/
theorem StrictHost.family (b : StrictHost host m live)
    {word entry : Usize} (merge : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (few : h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {pi : eval.outcome.Place} {rep : Rep} {el : Elems} {xs : List Nat}
    (sets : IdSetRep el.families xs) (short : xs.length < bound)
    {top : Bool} (flag : rep.is_top = ok top)
    (rows : top = true → ∃ answer dst, W.rows_given Lemma_irEvalStepsApplicationBuffer h pi () =
      ok (.Ok answer,dst,())) (key : Usize) :
    W.add_family (steps.ApplicationBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h key pi rep el state ⦃ r =>
      WorldEnded m live prior Halt.Stop (do
        let (a,t,e,_) ← W.add_family Lemma_irEvalStepsApplicationBuffer directIds h key pi rep el ()
        ok (a,t,e)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold eval.query.world.World.add_family
  rw [flag]
  cases top
  · simp only [bind_ok,Bool.false_eq_true,↓reduceIte,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  obtain ⟨answer,dst,ordinary⟩ := rows rfl
  simp only [bind_ok,↓reduceIte,ordinary,uncurry,query.astep.lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (b.family_rows width here paid few room cells items ordinary) ?_
  rintro ⟨out,t,s⟩ ⟨writes,space,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,
      from_halt,spec_ok]
    exact WorldEnded.stopped paid space stop rfl
  cases ok_injective same
  simp only [uncurry,bind_ok]
  cases answer
  case true =>
    simp only [↓reduceIte,uncurry,bind_ok,spec_ok]
    exact WorldEnded.granted space active pass rfl
  simp only [Bool.false_eq_true,↓reduceIte]
  refine WorldEnded.after_writes space paid ?_
  obtain ⟨vs,bill,next,⟨added,more,ins,ready,through,ord⟩ | ⟨reason,more,ins,halt⟩⟩ :=
    merge.decision_insert width active pass sets short (by omega) key
  all_goals have fit := bill.layout cells (by omega)
  case inr =>
    simp only [ins,uncurry,bind_ok,
      from_halt,spec_ok]
    exact WorldEnded.stopped pass fit halt rfl
  simp only [ins,direct_insert_id,ord,uncurry,bind_ok,
    spec_ok]
  exact WorldEnded.granted fit ready through rfl

end Lemma.Ir.Execution
