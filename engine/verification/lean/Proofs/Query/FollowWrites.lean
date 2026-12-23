module
public import Proofs.Query.FollowAlone
public import Proofs.Query.KeyTopWrites
public import Proofs.Memo.Checked

/-! Storage of the entries met while following supplied paths. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.Machine Follow PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {dense word : Usize} {limit : Nat}

theorem SlotsAt.publishes (entries : SlotsAt outcome.Entry host m live dense)
    (slots : FreshHost Usize host m live word) (width : m.bits = Usize.numBits)
    (cells : limit * dense.val < 2 ^ (m.bits - 1))
    (index : 4 * limit * word.val < 2 ^ (m.bits - 1)) :
    Publishes (stacks.VisitBuffer.Blanket host)
      (fun s _ => ScanActive m live prior s) (ScanDenied m prior) limit := by
  rintro s memo e dst ⟨xs,ax,here,paid⟩ lt absent pushed
  obtain ⟨g,observed⟩ := entries memo.entries here
  have space := memoWrite_layout (capacity := g.capacity memo.entries.val.length)
    (slots := memo.slots.val.length)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt lt)) cells)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt lt))) index)
  obtain ⟨t,run⟩ := MemoSpec.checked_push width slots observed here paid absent pushed
  refine ⟨t,?_⟩
  rcases run with ⟨call,next,pass⟩ | ⟨reason,call,stop⟩
  · exact .inl ⟨by simp only [stacks.VisitBuffer.Blanket.publish,call,bind_ok,uncurry],ScanActive.extend ax ⟨_,space,next,pass⟩⟩
  · exact .inr ⟨reason,memo,by simp only [stacks.VisitBuffer.Blanket.publish,call,bind_ok,uncurry],ScanDenied.extend ax ⟨_,space,stop⟩⟩

/-- Only the first read of each place publishes an entry. Every publication
uses the observed spare capacity and pays separately for index replacement. -/
theorem checked_met_on (entries : SlotsAt outcome.Entry host m live dense)
    (fresh : FreshHost outcome.Entry host m live dense)
    (slots : FreshHost Usize host m live word) (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {heap : heap.Heap} {w : Late.World} {A : Annotations}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {memo : outcome.Memo} {es : List Entry} (model : MetMemo w A nodes heap memo es)
    (len : es.length ≤ stepRoom) {known : given.KnownPaths}
    (pathsHeld : KnownHeld nodes heap w.ctx (Memo.ofEntries es) known)
    (initial : 16 * word.val < 2 ^ (m.bits - 1))
    (cells : es.length * dense.val < 2 ^ (m.bits - 1))
    (index : 4 * es.length * word.val < 2 ^ (m.bits - 1)) :
    paths.met_on (stacks.VisitBuffer.Blanket host) memo known state ⦃ r =>
      (∃ dst ys, r.1 = .Ok dst.entries ∧ ScanActive m live prior r.2 ∧
        paths.met_on plan.occurrences.Direct.Insts.Lemma_irEvalStacksVisitBuffer memo known () =
          ok (.Ok dst.entries,()) ∧ MetSub w A nodes heap es dst ys ∧
        ∀ kp ∈ known.paths.val, ∀ p ∈ kp.reads.val, ∀ π, PlaceRep nodes heap p π →
          ∃ o, Memo.ofEntries ys π = some o) ∨
      ∃ reason, r.1 = .Err reason ∧ ScanDenied m prior r.2 reason ⦄ := by
  refine met_on_spec _ (fun s _ => ScanActive m live prior s) (ScanDenied m prior)
    hn hw model len pathsHeld state ?_ (entries.publishes slots width cells index)
  intro start ordinary
  unfold outcome.Memo.new at ordinary
  have room := memoStart_layout (roots := (0#usize).val) (entry := dense.val) (by simp) initial
  obtain ⟨next,run⟩ := MemoSpec.checked_new width fresh slots here paid 0#usize ordinary
  refine ⟨next,?_⟩
  rcases run with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
  · exact .inl ⟨call,_,room,active,pass⟩
  · exact .inr ⟨reason,call,_,room,stop⟩

end Lemma.Ir.Execution
