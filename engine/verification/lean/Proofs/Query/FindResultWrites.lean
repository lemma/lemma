module

public import Proofs.Query.ListPayment
public import Proofs.Query.RustLists1FindRead

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {g : Gathered}
    {rs : List Place} {C : ARep} {any : Bool}

abbrev FindResults (M : Type) := Result (core.result.Result Unit query.table.Halt × Gathered × M)

/-- A scan that completes keeps exactly the reads and joined values of the
    direct scan. A stopped scan can retain the partly written buffer. -/
def FindRun (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (post : Gathered → Prop) (checked : FindResults M) (ordinary : FindResults Unit) : Prop :=
  ∃ writes, Addressable m.bits writes ∧ ∃ next,
    (∃ dst, checked = ok (.Ok (),dst,next) ∧ live next (prior ++ writes) ∧
      Passed m (prior ++ writes) ∧ ordinary = ok (.Ok (),dst,()) ∧ post dst) ∨
    ∃ reason discarded, checked = ok (.Err (.Stop reason),discarded,next) ∧
      GrowthStop m (prior ++ writes) reason

variable {post : Gathered → Prop}

theorem GatherResult.then_find
    {checked : Result (core.result.Result Unit storage.Stop × Gathered × M)}
    {ordinary : Result Gathered}
    {k : core.result.Result Unit storage.Stop × Gathered × M → FindResults M}
    {d : Gathered → FindResults Unit}
    (op : GatherResult m live prior checked ordinary)
    (denied : ∀ s g t, k (.Err s,g,t) = ok (.Err (.Stop s),g,t))
    (next : ∀ dst t xs, live t (prior ++ xs) → Passed m (prior ++ xs) → ordinary = ok dst →
      FindRun m live (prior ++ xs) post (k (.Ok (),dst,t)) (d dst)) :
    FindRun m live prior post (Std.bind checked k) (Std.bind ordinary d) := by
  obtain ⟨xs,ax,t,⟨dst,call,active,grants,direct⟩ | ⟨s,g,call,stop⟩⟩ := op
  · rw [call,bind_ok,direct,bind_ok]
    obtain ⟨ys,ay,z,run⟩ := next dst t xs active grants direct
    exact ⟨_,ax.append ay,z,by rwa [← List.append_assoc]⟩
  · rw [call,bind_ok]
    exact ⟨_,ax,t,.inr ⟨s,g,denied s g t,stop⟩⟩

theorem MergeHost.find_flag (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (start : 16 * 8 < 2 ^ (m.bits - 1)) (top : Bool) (g : Gathered)
    {k : core.result.Result query.table.Rep storage.Stop × M → FindResults M}
    {d : query.table.Rep → FindResults Unit}
    (denied : ∀ s t, k (.Err s,t) = ok (.Err (.Stop s),g,t))
    (next : ∀ dst t xs, live t (prior ++ xs) → Passed m (prior ++ xs) →
      blankViolation top = ok dst →
      FindRun m live (prior ++ xs) post (k (.Ok dst,t)) (d dst)) :
    FindRun m live prior post
      (Std.bind (lists.violation_rep (table.IndexBuffer.Blanket host) top state) k)
      (Std.bind (blankViolation top) d) := by
  obtain ⟨xs,ax,t,⟨dst,call,active,grants,direct⟩ | ⟨reason,call,stop⟩⟩ :=
    b.violation_checked top width here paid start
  · rw [call,bind_ok,direct,bind_ok]
    obtain ⟨ys,ay,z,run⟩ := next dst t xs active grants direct
    exact ⟨_,ax.append ay,z,by rwa [← List.append_assoc]⟩
  · rw [call,bind_ok]
    exact ⟨_,ax,t,.inr ⟨reason,g,denied reason t,stop⟩⟩

theorem gathered_after_join (hw : WfHeap nodes h) (hg : GatheredRep nodes h g C rs any)
    {r : query.table.Rep} {B : ARep} (hr : RepRep nodes h r B)
    (cap : C.size + B.size ≤ bound) (room : bound + 2 ≤ Usize.max)
    {dst : Gathered} (join : Lemma.Link.QueryLists.directJoinRep g r = ok dst) :
    ∃ A, GatheredRep nodes h dst A rs true := by
  obtain ⟨j,hj,A,hA,_⟩ := spec_imp_exists (rep_join_spec_wf hw hg.1 hr (by omega))
  have call := direct_copy_result (call := query.table.Rep.try_join directIds g.rep r ()) hj
  simp only [Lemma.Link.QueryLists.directJoinRep,Gathered.try_join_rep,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied] at join
  cases ok_injective join
  exact ⟨_,hA,hg.2.1,rfl⟩

theorem MergeHost.find_join (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes h) (hg : GatheredRep nodes h g C rs any)
    {r : query.table.Rep} {B : ARep} (hr : RepRep nodes h r B)
    (space : 6 * h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    {k : core.result.Result Unit storage.Stop × Gathered × M → FindResults M}
    {d : Gathered → FindResults Unit}
    (denied : ∀ s g t, k (.Err s,g,t) = ok (.Err (.Stop s),g,t))
    (next : ∀ dst t xs A, live t (prior ++ xs) → Passed m (prior ++ xs) →
      GatheredRep nodes h dst A rs true →
      FindRun m live (prior ++ xs) post (k (.Ok (),dst,t)) (d dst)) :
    FindRun m live prior post
      (Std.bind (g.try_join_rep (table.IndexBuffer.Blanket host) r state) k)
      (Std.bind (Lemma.Link.QueryLists.directJoinRep g r) d) := by
  have cap : C.size + B.size ≤ bound := by
    have := repRep_size hg.1
    have := repRep_size hr
    omega
  refine GatherResult.then_find (b.gather_rep width here paid hg hr cap room cells start) denied ?_
  intro dst t xs active pass join
  obtain ⟨A,valid⟩ := gathered_after_join hw hg hr cap room join
  exact next _ t xs A active pass valid

theorem MergeHost.find_read (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (hg : GatheredRep nodes h g C rs any)
    {p : outcome.Place} {π : Place} (hp : PlaceRep nodes h p π)
    (few : rs.length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    {k : core.result.Result Unit storage.Stop × Gathered × M → FindResults M}
    {d : Gathered → FindResults Unit}
    (denied : ∀ s g t, k (.Err s,g,t) = ok (.Err (.Stop s),g,t))
    (next : ∀ dst t xs paths, live t (prior ++ xs) → Passed m (prior ++ xs) →
      GatheredRep nodes h dst C paths any → paths.length ≤ rs.length + 1 →
      FindRun m live (prior ++ xs) post (k (.Ok (),dst,t)) (d dst)) :
    FindRun m live prior post
      (Std.bind (g.try_read (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) p state) k)
      (Std.bind (Lemma.Link.QueryLists.directRead g p) d) := by
  refine GatherResult.then_find (b.gather_read slots width here paid hn hw hg hp few
    room cells start bytes) denied ?_
  intro dst t xs active pass read
  have spec := gathered_read_spec hn hw hg hp (by omega)
  rw [read,spec_ok] at spec
  exact next _ t xs _ active pass spec.1 (by split <;> simp)

end Lemma.Ir.Execution
