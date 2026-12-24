module
public import Proofs.ExecutionStrict
public import Proofs.Paths.IntakeWrites
public import Proofs.Machine.KnownValue

/-! A supplied value visits one persistent path cache and a temporary
table of distinct named paths. Both share the caller's grant history. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PathsSpec PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {start prior : List Event} {limit : Nat} {s t : M} {reason : storage.Stop}

def CacheLive (m : Machine) (live : M → List Event → Prop) (start : List Event)
    (limit : Nat) (s : M) : Prop :=
  ∃ writes, PathWrites limit writes ∧ live s (start ++ writes) ∧ Passed m (start ++ writes)

def CacheStop (m : Machine) (start : List Event) (limit : Nat) (reason : storage.Stop) : Prop :=
  ∃ writes, PathWrites limit writes ∧ GrowthStop m (start ++ writes) reason

theorem cache_advance {b : PathsSpec.IntakeHost host m live} {initial : M} {writes : List Event}
    (sizes : PathSizes b) (earlier : PathWrites limit writes)
    (history : PathHistory limit b initial (start ++ writes) s prior) :
    CacheLive m live start limit s := by
  obtain ⟨suffix,more,rfl⟩ := history.writes sizes
  refine ⟨_,earlier.append more,?_⟩
  rw [← List.append_assoc]
  exact history.current

theorem cache_failure {b : PathsSpec.IntakeHost host m live} {initial : M} {writes : List Event}
    (sizes : PathSizes b) (earlier : PathWrites limit writes)
    (stop : PathStop limit b initial (start ++ writes) s reason) :
    CacheStop m start limit reason := by
  obtain ⟨suffix,more,failure⟩ := PathStop.writes sizes stop
  exact ⟨_,earlier.append more,by rwa [← List.append_assoc]⟩

def cachePaths (b : StrictHost host m live) (start : List Event) (limit : Nat) :
    PathModel (paths.PathBuffer.Blanket host) limit where
  live := CacheLive m live start limit
  stopped := fun _ => CacheStop m start limit
  ascend := by
    rintro state above step out ⟨writes,earlier,here,paid⟩ small few pushed
    refine spec_mono (checked_ascend (b := b.cache) (.startAt here paid)
      above step small few pushed) ?_
    rintro ⟨decision,next,v⟩ post
    cases decision with
    | Err => exact cache_failure b.pathSizes earlier post
    | Ok =>
      obtain ⟨⟨_,hist⟩,eq⟩ := post
      exact ⟨cache_advance b.pathSizes earlier hist,eq⟩
  remember := by
    rintro state ps p f ix v ⟨writes,earlier,here,paid⟩ small few sizes inserted pushed
    refine spec_mono (checked_remember (b := b.cache) (.startAt here paid)
      ps p f small few sizes inserted pushed) ?_
    rintro ⟨decision,next,out⟩ post
    cases decision with
    | Err => exact cache_failure b.pathSizes earlier post
    | Ok =>
      obtain ⟨⟨_,hist⟩,eq⟩ := post
      exact ⟨cache_advance b.pathSizes earlier hist,eq⟩

/-- Registration only needs a bound on the number of occupied entries.
Graph node identifiers may differ from insertion positions. -/
theorem StrictHost.register_path (b : StrictHost host m live)
    {state : M} {base ix : paths.PathIndex} {path value : Usize} {added : Bool}
    (active : CacheLive m live start limit state)
    (space : ∀ t, cachedTable base t → t.entries.val.length < limit)
    (direct : base.insert path 0#usize value = ok (added,ix)) :
    paths.PathBuffer.Blanket.register host state base path value ⦃ r => match r.1 with
      | .Err reason => CacheStop m start limit reason
      | .Ok yes => CacheLive m live start limit r.2.1 ∧ yes = added ∧ r.2.2 = ix ⦄ := by
  obtain ⟨writes,earlier,here,paid⟩ := active
  obtain ⟨t,out,table,write,eq⟩ := index_input direct
  have slots : PathWrites limit
      (if base.table.isNone then freshEvents 16 b.cache.word.val else []) := by
    split
    · exact .start b.pathSizes.word
    · exact .empty
  obtain ⟨mid,⟨created,active,granted⟩ | ⟨reason,created,stop⟩⟩ :=
    get_table b.cache table here paid
  · obtain ⟨g,entries⟩ := b.cache.entries t active
    have small : t.entries.val.length < limit := space t table
    have dense : PathWrites limit
        (keyInsertEvents g b.cache.entry b.cache.word t (path,0#usize,0#usize)) :=
      .insert b.pathSizes.entry b.pathSizes.word small (Lemma.Bytes.grownSlots_le _)
    obtain ⟨next,⟨stored,good,pass⟩ | ⟨reason,stored,denied⟩⟩ :=
      insert_at b.cache.width b.cache.slots active granted (fun _ => entries) write
    · have checked : paths.PathBuffer.Blanket.register host state base path value =
          ok (.Ok added,next,ix) := by
        have same : ix = ⟨some out⟩ := by cases ix; exact congrArg paths.PathIndex.mk eq
        subst ix
        cases ht : base.table <;> simp [getTable,ht] at created <;> simp_all only <;>
          simp [paths.PathBuffer.Blanket.register,ht,core.option.Option.is_none,
            created,stored,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      rw [checked,spec_ok]
      refine ⟨⟨_,(earlier.append slots).append dense,?_,?_⟩,rfl,rfl⟩
      · simpa only [List.append_assoc] using good
      · simpa only [List.append_assoc] using pass
    · have checked : paths.PathBuffer.Blanket.register host state base path value =
          ok (.Err reason,next,⟨some t⟩) := by
        cases ht : base.table <;> simp [getTable,ht] at created <;> simp_all only <;>
          simp [paths.PathBuffer.Blanket.register,ht,core.option.Option.is_none,
            created,stored,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      rw [checked,spec_ok]
      exact ⟨_,(earlier.append slots).append dense,by simpa only [List.append_assoc] using denied⟩
  · have checked : paths.PathBuffer.Blanket.register host state base path value =
        ok (.Err reason,mid,base) := by
      cases ht : base.table <;> simp [getTable,ht] at created
      simp [paths.PathBuffer.Blanket.register,ht,created,core.option.Option.is_none,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    rw [checked,spec_ok]
    exact ⟨_,earlier.append slots,by simpa only [List.append_assoc] using stop⟩

theorem checkedIndex {T : Type} {stride : Usize} (b : StrictHost host m live)
    (start : List Event) (limit : Nat) (slotsAt : SlotsAt T host m live stride)
    (size : stride.val ≤ 96) :
    Lemma.Machine.KnownModel (cachePaths b start limit) (plan.typing.Slot.Blanket T host) where
  register := by
    intro state base keys path value added ix active index few direct
    exact b.register_path active (fun t table => by rw [cached_length table index]; exact few) direct
  store := by
    rintro state row path out ⟨writes,earlier,here,paid⟩ small few pushed
    simp only
    obtain ⟨g,next,step⟩ := SlotsAt.write slotsAt b.cache.width here paid path small
    have cost : PathWrites limit (g.push stride.val row.val.length) := .push size few
    rcases step with ⟨dst,save,full,alive,pass⟩ | ⟨reason,save,stop⟩
    · rw [pushed] at full
      cases ok_injective full
      rw [save,spec_ok]
      exact ⟨⟨_,earlier.append cost,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩,rfl⟩
    · rw [save,spec_ok]
      exact ⟨_,earlier.append cost,by rwa [← List.append_assoc]⟩

open Lemma.Machine

theorem checkedKnown (b : StrictHost host m live) (start : List Event) (limit : Nat) :
    KnownModel (cachePaths b start limit) (plan.typing.Slot.Blanket given.KnownPath host) :=
  checkedIndex b start limit b.pathSlots b.knownSize

/-- Resolve all named paths before shape validation. A stopped walk can
have extended the private fact cache, but it never writes to the heap. -/
theorem StrictHost.resolve_amounts {ctx : context.Ctx} {h : heap.Heap} {c : Ctx}
    {cache : paths.Paths} {ps : List Usize} {known : given.KnownPaths}
    {am : alloc.vec.Vec Usize} {rv : Usize} {value : ReqVal}
    (b : StrictHost host m live) (here : live s prior) (paid : Passed m prior)
    (env : PathsSpec.PEnv ctx.program.exprs.nodes.val ctx h c)
    (inv : PathsInv ctx h c cache ps) (base : KnownBase c h known [])
    (room : h.cells.val.length < Usize.max)
    (rep : ReqValRep ctx.request.values.val h rv.val value) (fit : ReqStepRoom value)
    (collect : ctx.request.amounts rv = ok am) :
    let attempt := paths.Paths.try_know_amounts (paths.PathBuffer.Blanket host)
      (plan.typing.Slot.Blanket given.KnownPath host) cache ctx h known (alloc.vec.Vec.deref am) s
    ∃ writes, PathWrites (h.cells.val.length + 1) writes ∧ ∃ next dst more,
      (attempt = ok (.Ok (),dst,more,next) ∧
        cache.know_amounts ctx h known (alloc.vec.Vec.deref am) = ok (dst,more) ∧
        KnownNamed c h more value ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, attempt = ok (.Err reason,dst,more,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨_,raw,ys,ids,names⟩ := spec_imp_exists (amounts_spec rep fit)
  rw [collect] at raw
  cases ok_injective raw
  have active : (cachePaths b prior (h.cells.val.length + 1)).live s :=
    ⟨[],.empty,by simpa using here,by simpa using paid⟩
  obtain ⟨⟨decision,dst,more,next⟩,call,post⟩ := spec_imp_exists
    (try_know_amounts_spec (checkedKnown b prior _) active env inv base room (by omega) am ys ids)
  cases decision with
  | Err reason =>
    obtain ⟨writes,bill,stop⟩ := post
    exact ⟨_,bill,next,dst,more,.inr ⟨reason,call,stop⟩⟩
  | Ok =>
    obtain ⟨⟨writes,bill,alive,pass⟩,plain,_,_,_,seen⟩ := post
    obtain ⟨qs,result,_,included,_⟩ := seen.base room base
    have origins := amountIds_flat ids
    rw [names] at origins
    have named : KnownNamed c h more value := result.named fun key member => by
      obtain ⟨q,hq,hp⟩ := FFold.forall₂_right_mem origins member
      exact ⟨q,included q hq,hp⟩
    refine ⟨_,bill,next,dst,more,.inl ⟨call,?_,named,alive,pass⟩⟩
    unfold paths.Paths.know_amounts
    rw [plain]
    simp [uncurry]

theorem RouteWrites.layout {bits bound events work}
    (record : RouteWrites bound (Collection bound 0 16) events) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | @reads stride count size few =>
    have fits : count * stride < 2 ^ (bits - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul few size) (by omega)
    by_cases zero : count = 0 <;> simp [Addressable,freshEvents,zero,fits]
  | cache hist => exact hist.layout (work := work + 1) (by omega) cells
  | heap hist => exact hist.layout (by omega) (by omega)
  | append _ _ a b => exact a.append b

/-- Each resolved path requests space once. A denied request is recorded
in the same history as the paths already resolved. -/
def checkedRoutes (b : StrictHost host m live) (width : m.bits = Usize.numBits)
    (prior : List Event) (bound limit : Nat) (le : bound ≤ limit) :
    Lemma.Machine.RouteModel (plan.premises.TableBuffer.Blanket outcome.Place host) bound where
  live s := ∃ writes, RouteWrites limit (Collection limit 0 16) writes ∧ live s (prior ++ writes) ∧ Passed m (prior ++ writes)
  stopped _ reason := ∃ writes, RouteWrites limit (Collection limit 0 16) writes ∧ GrowthStop m (prior ++ writes) reason
  reserve := by
    rintro state ⟨xs,bill,here,paid⟩ count small
    obtain ⟨next,⟨call,alive,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
      CopyTrace.checked_fresh b.places width ⟨here,paid⟩ count
    all_goals
      change plan.premises.TableBuffer.Blanket.fresh outcome.Place host state count = _ at call
      simp only [call,spec_ok]
    · refine ⟨⟨_,bill.append (.reads (count := count.val) b.placeSize (by omega)),?_⟩,trivial⟩
      rw [← List.append_assoc]
      exact ⟨alive,pass⟩
    · refine ⟨_,bill.append (.reads (count := count.val) b.placeSize (by omega)),?_⟩
      rw [← List.append_assoc]
      rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

/-- A successful lookup pays only for the path index, the retained row and
the actual heap growth. A failure at any of these points retains its prefix. -/
theorem checkedFind (b : StrictHost host m live) (width : m.bits = Usize.numBits)
    (prior : List Event) (bound limit : Nat) (le : bound ≤ limit) :
    FindStorage (paths.PathBuffer.Blanket host) (plan.typing.Slot.Blanket paths.Found host)
      (steps.ApplicationBuffer.Blanket host) (cells.FrameBuffer.Blanket host) limit
      (checkedRoutes b width prior bound limit le).live (checkedRoutes b width prior bound limit le).stopped where
  cache := by
    rintro state ⟨xs,bill,here,paid⟩
    refine ⟨cachePaths b (prior ++ xs) (limit + 1),
      checkedIndex b _ _ b.foundSlots b.foundSize,⟨[],.empty,by simpa using here,by simpa using paid⟩,?_,?_⟩
    · rintro t ⟨ys,hist,active,pass⟩
      exact ⟨_,bill.append (.cache hist),by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
    · rintro t reason ⟨ys,hist,stop⟩
      exact ⟨_,bill.append (.cache hist),by rwa [← List.append_assoc]⟩
  frame := by
    rintro state ⟨xs,bill,here,paid⟩ h i owner f out room few made
    unfold cells.make_frame at made
    obtain ⟨ys,hist,t,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
      b.arguments.single (d := .FrameRoot i owner) (bound := limit) (length := 0)
        width here paid trivial (by omega) few made
    · refine ⟨t,.inl ⟨?_,_,bill.append (.heap hist),by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩⟩
      simp [cells.FrameBuffer.Blanket.frame,heap.Heap.try_frame,call,uncurry]
    · refine ⟨t,.inr ⟨reason,?_,_,bill.append (.heap hist),by rwa [← List.append_assoc]⟩⟩
      simp [cells.FrameBuffer.Blanket.frame,heap.Heap.try_frame,call,uncurry]
  root := by
    rintro state ⟨xs,bill,here,paid⟩ h d id out room few args made
    unfold cells.make_instance at made
    obtain ⟨ys,hist,t,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
      b.arguments.complete (bound := limit) (length := 0)
        width here paid (by omega) few args (by simp [deref_val])
        (instance_payload d 0#usize (alloc.vec.Vec.new heap.Arg).deref) made
    · refine ⟨t,.inl ⟨?_,_,bill.append (.heap hist),by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩⟩
      simp [steps.ApplicationBuffer.Blanket.instance,heap.Heap.try_instance,call,uncurry]
    · refine ⟨t,.inr ⟨reason,?_,_,bill.append (.heap hist),by rwa [← List.append_assoc]⟩⟩
      simp [steps.ApplicationBuffer.Blanket.instance,heap.Heap.try_instance,call,uncurry]

end Lemma.Ir.Execution
