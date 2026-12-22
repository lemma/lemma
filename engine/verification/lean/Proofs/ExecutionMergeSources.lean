module
public import Proofs.ExecutionMerge
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.Replay

/-! The source index and the output grow independently. In particular a
refused output append can follow a successful insertion into the index. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {cells : List heap.Cell}
    {v : alloc.vec.Vec Usize} {t : table.KeyTable} {i : Usize}

structure Recorded (cells : List heap.Cell) (v : alloc.vec.Vec Usize) (t : table.KeyTable) :
    Prop where
  seen : S1Seen t v.val
  unique : v.val.Nodup
  sources : ∀ x ∈ v.val, S1Pool cells x

theorem Recorded.few (h : Recorded cells v t) (first : cells[0]? = some .PathEnd) :
    v.val.length < cells.length :=
  s1_nodup_len _ h.unique _ (List.getElem?_eq_some_iff.mp first).1
    (fun x mem => (s1_pool_lt first (h.sources x mem)).1)
    (fun x mem => (s1_pool_lt first (h.sources x mem)).2)

theorem Recorded.add (h : Recorded cells v t) {x : Usize} (source : S1Pool cells x)
    {out : table.KeyTable} {dst : alloc.vec.Vec Usize}
    (seen : S1Seen out (S1Keep v.val x)) (eq : dst.val = S1Keep v.val x) :
    Recorded cells dst out := by
  constructor
  · rw [eq]; exact seen
  · rw [eq]; exact s1_keep_nodup h.unique x
  · rw [eq]
    intro y mem
    rcases s1_mem_keep mem with found | rfl
    · exact h.sources _ found
    · exact source

theorem MergeHost.row {state : M} {prior : List Event} {v : alloc.vec.Vec Usize}
    {t : table.KeyTable} (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (first : cells[0]? = some .PathEnd) (room : cells.length + 2 ≤ Usize.max)
    (ss : Slice Usize) (source : ∀ x ∈ ss.val, S1Pool cells x)
    (kept : Recorded cells v t) (i : Usize) :
    ∃ writes, MergeWrites cells.length writes ∧ ∃ next,
      (∃ dst index, outcomes.merge_sources_loop (outcomes.SourceBuffer.Blanket host)
        v t ss state i = ok (.Ok (),dst,index,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes) ∧ Recorded cells dst index ∧
        dst.val = (ss.val.drop i.val).foldl S1Keep v.val) ∨
      ∃ reason dst index, outcomes.merge_sources_loop (outcomes.SourceBuffer.Blanket host)
        v t ss state i = ok (.Err reason,dst,index,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold outcomes.merge_sources_loop
  rw [loop.eq_1]
  dsimp only
  simp only [outcomes.merge_sources_loop.body]
  by_cases done : i ≥ ss.len
  · have ge : ss.val.length ≤ i.val := by scalar_tac
    exact ⟨[],.empty,state,.inl ⟨v,t,by simp [done],by simpa using here,by simpa using paid,
      kept,by simp [List.drop_eq_nil_of_le ge]⟩⟩
  have lt : i.val < ss.val.length := by scalar_tac
  have few := kept.few first
  let x := ss.val[i.val]
  have src : S1Pool cells x := source _ (List.getElem_mem lt)
  have pick : Slice.index_usize ss i = ok x := typ_slice_index ss i _ (List.getElem?_eq_getElem lt)
  obtain ⟨⟨added,out⟩,ins,hadded,seen⟩ := spec_imp_exists
    (s1_seen_insert t v.val x kept.seen (by omega))
  obtain ⟨writes,charge,mid,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
    b.mark (bound := cells.length) width here paid (kept.seen.2.1.trans_lt few) ins
  case inr =>
    refine ⟨_,charge,mid,.inr ⟨reason,v,t,?_,stop⟩⟩
    simp [done,pick,outcomes.SourceBuffer.Blanket.remember,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨j,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have hj : j.val = i.val + 1 := by scalar_tac
  have drop : ss.val.drop i.val = x :: ss.val.drop j.val := by
    rw [hj,List.drop_eq_getElem_cons lt]
  simp only [done,ite_false,pick,bind_ok,uncurry,outcomes.SourceBuffer.Blanket.remember,call,
    core.result.Result.Insts.CoreOpsTry.branch,drop,List.foldl_cons]
  cases added
  · have same : v.val = S1Keep v.val x := by
      have : x ∈ v.val := by by_contra absent; cases hadded.mpr absent
      simp [S1Keep,this]
    obtain ⟨later,bill,next,run⟩ :=
      b.row width active pass first room ss source (kept.add src seen same) j
    refine ⟨_,.append charge bill,next,?_⟩
    rw [← List.append_assoc,← same]
    simpa only [outcomes.merge_sources_loop,outcomes.merge_sources_loop.body,
      outcomes.SourceBuffer.Blanket.remember,core.result.Result.Insts.CoreOpsTry.branch,
      uncurry,Bool.false_eq_true,ite_false,inc,bind_ok] using run
  · obtain ⟨g,u,⟨dst,store,push,ready,passed⟩ | ⟨reason,store,stop⟩⟩ :=
      SlotsAt.write b.ids (v := v) width active pass x (by omega)
    case inr =>
      refine ⟨_,.append charge (.push (g := g) b.wordSize few),u,.inr ⟨reason,v,out,?_,?_⟩⟩
      · simp [store,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rw [← List.append_assoc]; exact stop
    have same : dst.val = S1Keep v.val x := by
      simp [Replay.vec_push_ok_val push,S1Keep,hadded.mp rfl]
    obtain ⟨later,bill,next,run⟩ :=
      b.row width ready passed first room ss source (kept.add src seen same) j
    refine ⟨_,.append (.append charge (.push (g := g) b.wordSize few)) bill,next,?_⟩
    rw [← List.append_assoc,← List.append_assoc,← same]
    simpa only [outcomes.merge_sources_loop,outcomes.merge_sources_loop.body,
      outcomes.SourceBuffer.Blanket.remember,ite_true,store,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,inc,bind_ok] using run
termination_by ss.val.length - i.val
decreasing_by all_goals omega

end Lemma.Ir.Execution
