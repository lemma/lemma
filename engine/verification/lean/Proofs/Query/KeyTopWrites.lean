module
public import Proofs.Query.KeyDirectSpec
public import Proofs.Query.SizeAStepAt
public import Proofs.Query.BodyReads

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {πs : List Place}
    {v : Slice outcome.Place} {rho : outcome.Place} {π : Place}

/-- A keyed scan can grow several different vectors at the same row. The next
    write starts at the end of the actual prefix granted by the caller. -/
def ScanActive (m : Machine) (live : M → List Event → Prop) (prior : List Event) (s : M) : Prop :=
  ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)

def ScanDenied (m : Machine) (prior : List Event) (_ : M) (reason : storage.Stop) : Prop :=
  ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason

theorem ScanActive.start (here : live state prior) (paid : Passed m prior) :
    ScanActive m live prior state :=
  ⟨[],by simp [Addressable],by simpa,by simpa⟩

theorem ScanActive.extend {prior xs : List Event} {next : M}
    (cost : Addressable m.bits xs) (run : ScanActive m live (prior ++ xs) next) :
    ScanActive m live prior next := by
  obtain ⟨ys,space,here,paid⟩ := run
  exact ⟨_,cost.append space,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩

theorem ScanDenied.extend {prior xs : List Event} {next : M} {reason : storage.Stop}
    (cost : Addressable m.bits xs) (run : ScanDenied m (prior ++ xs) next reason) :
    ScanDenied m prior next reason := by
  obtain ⟨ys,space,stop⟩ := run
  exact ⟨_,cost.append space,by rwa [← List.append_assoc]⟩

theorem MergeHost.key_top (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (active : ScanActive m live prior state)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (hr : PlaceRep nodes h rho π)
    (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    (few : πs.length + 1 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    lists.top_reading (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) rho v state ⦃ r =>
      (ScanActive m live prior r.2 ∧ ∃ res, r.1 = .Ok res ∧ readTop rho v = ok res) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ ScanDenied m prior r.2 reason ⦄ := by
  obtain ⟨xs,ax,here,paid⟩ := active
  unfold lists.top_reading
  obtain ⟨ys,cy,s,⟨g,create,ready,pass,direct⟩ | ⟨reason,no,stop⟩⟩ :=
    b.gather_start width here paid
  all_goals have ay := ax.append (cy.layout (by omega) start)
  case inr =>
    simp only [no,uncurry,bind_ok,lists.allocated,QueryWorld.branch_err',
      QueryWorld.from_residual_err',spec_ok]
    exact .inr ⟨reason,rfl,_,ay,by rwa [← List.append_assoc]⟩
  simp only [create,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok']
  have hg := Lemma.Size.spec_out (gathered_new_spec nodes h) direct
  obtain ⟨zs,cz,t,⟨r,rep,valid,grants,ordinary⟩ | ⟨reason,no,stop⟩⟩ :=
    b.violation_checked true width ready pass start
  all_goals have az := ay.append cz
  case inr =>
    simp only [no,uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
    exact .inr ⟨reason,rfl,_,az,by simpa only [List.append_assoc] using stop⟩
  simp only [rep,uncurry,bind_ok,QueryWorld.branch_ok']
  change directTop = ok r at ordinary
  have ht := Lemma.Size.spec_out (top_rep_spec nodes h) ordinary
  have zero : ARep.empty.size + topR.size = 0 := by rw [aRep_empty_size0]; rfl
  obtain ⟨us,cu,u,⟨joined,join,next,pass1,eq⟩ | ⟨reason,discard,no,stop⟩⟩ :=
    b.gather_rep width valid grants hg ht (by rw [zero]; omega) room cells start
  all_goals have au := az.append cu
  case inr =>
    simp only [no,uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
    exact .inr ⟨reason,rfl,_,au,by simpa only [List.append_assoc] using stop⟩
  simp only [join,uncurry,bind_ok,QueryWorld.branch_ok']
  obtain ⟨_,hj,_,_⟩ := Lemma.Size.spec_out (gathered_join_rep_spec hw hg ht
    (by rw [zero]; omega) exact_empty topR_exact) eq
  obtain ⟨vs,cv,y,⟨first,read,a1,p1,read1⟩ | ⟨reason,discard,no,stop⟩⟩ :=
    b.gather_read slots width next pass1 hn hw hj hr (by simp; omega) room cells start bytes
  all_goals have av := au.append cv
  case inr =>
    simp only [no,uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
    exact .inr ⟨reason,rfl,_,av,by simpa only [List.append_assoc] using stop⟩
  simp only [read,uncurry,bind_ok,QueryWorld.branch_ok']
  obtain ⟨hf,_⟩ := Lemma.Size.spec_out (gathered_read_spec hn hw hj hr (by simp; omega)) read1
  simp only [List.not_mem_nil,↓reduceIte,List.nil_append] at hf
  obtain ⟨ws,cw,z,⟨out,reads,a2,p2,read2⟩ | ⟨reason,discard,no,stop⟩⟩ :=
    b.read_bodies slots width a1 p1 hn hw hp hf (by simp; omega) room cells start bytes
  all_goals have aw := av.append cw
  case inr =>
    simp only [no,uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
    exact .inr ⟨reason,rfl,_,aw,by simpa only [List.append_assoc] using stop⟩
  simp only [reads,uncurry,bind_ok,QueryWorld.branch_ok']
  obtain ⟨answer,result,_⟩ := spec_imp_exists (gathered_into_result_spec out)
  rw [result,bind_ok,spec_ok]
  refine .inl ⟨⟨_,aw,by simpa only [List.append_assoc] using a2,
    by simpa only [List.append_assoc] using p2⟩,answer,rfl,?_⟩
  simp only [readTop,direct,bind_ok,ordinary,eq,read1,read2,result]

end Lemma.Ir.Execution
