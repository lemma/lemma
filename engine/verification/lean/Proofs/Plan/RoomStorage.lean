module
public import Specification.Ir.IndexStorage
public import Proofs.Plan.CheckedTable
public import Proofs.Plan.RoomBuffers
public import Proofs.ExecutionFresh

/-! The three fresh buffers in the room check. The checked index has a different
slot count from the ordinary index, but gives exactly the same tree count. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open HeapSpec TableSpec

def SlotTrace (count : Usize) (slots : alloc.vec.Vec Usize) : Prop :=
  Lemma.Machine.History (eval.table.KeyTable.try_empty_loop.body count)
    (fun s _ => s.val.length ≤ count.val ∧ s.val = List.replicate s.val.length 0#usize)
    (alloc.vec.Vec.new Usize) slots

theorem clear_slots (count : Usize) :
    eval.table.KeyTable.try_empty_loop (alloc.vec.Vec.new Usize) count ⦃ slots =>
      SlotTrace count slots ∧ slots.val = List.replicate count.val 0#usize ⦄ := by
  unfold eval.table.KeyTable.try_empty_loop SlotTrace
  apply QueryWorld.invariantHistory
    (post := fun s : alloc.vec.Vec Usize => s.val = List.replicate count.val 0#usize) (measure := fun s : alloc.vec.Vec Usize => count.val - s.val.length)
    (inv := fun s => s.val.length ≤ count.val ∧ s.val = List.replicate s.val.length 0#usize)
  · rintro slots ⟨le,zeros⟩
    unfold eval.table.KeyTable.try_empty_loop.body
    by_cases active : alloc.vec.Vec.len slots < count
    · have lt : slots.val.length < count.val := by clear zeros; scalar_tac
      simp only [active, ite_true]
      step with alloc.vec.Vec.push_spec slots 0#usize (by clear zeros; scalar_tac) as ⟨more, hm⟩
      rw [hm,List.length_append,List.length_singleton,List.replicate_succ']
      exact ⟨by omega, congrArg (· ++ [0#usize]) zeros, by omega⟩
    · have eq : slots.val.length = count.val := by clear zeros; scalar_tac
      simp only [active, ite_false, spec_ok]
      exact eq ▸ zeros
  · simp

theorem same_count {n : Nat} {r s : core.result.Result Usize eval.storage.Stop}
    (a : Counted n r) (b : Counted n s) : r = s := by
  cases r <;> cases s <;> simp only [Counted] at a b
  · exact congrArg _ (usize_ext (a.1.trans b.1.symm))
  · omega
  · omega
  · exact congrArg _ (a.1.trans b.1.symm)

variable {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
  {A : Annotations} {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {state : M} {prior : List Event} {live : M → List Event → Prop} {word entry : Usize}

theorem checked_index (data : DataRoom rp ra) (count : Usize)
    (hc : count.val = 2 * ra.members.val.length + 1) :
    ∃ slots idx, eval.table.KeyTable.try_empty_loop (alloc.vec.Vec.new Usize) count = ok slots ∧
      SlotTrace count slots ∧
      let start : eval.table.KeyTable := ⟨alloc.vec.Vec.new eval.table.KeyEntry,slots⟩
      eval.context.index_members ra start = ok idx ∧
      KeyTableRep idx (onTwo (memberAnnAt ra)) ∧
      IndexTrace ra (fun _ s => s = count.val) start idx := by
  obtain ⟨slots, init, traceSlots, zeros⟩ := spec_imp_exists (clear_slots count)
  let start : eval.table.KeyTable := ⟨alloc.vec.Vec.new eval.table.KeyEntry,slots⟩
  have wf : WfKeyTable start := by
    refine (wfKeyTable_iff _).mpr ⟨by simp [start,keysOf], ?_, ?_⟩
    · simp [start, zeros, hc]
    · simp only [start,zeros]
      exact TableSpec.slotsOf_replicate _ _
  have rep : KeyTableRep start (fun _ _ _ => none) :=
    ⟨wf,fun a b c => by simp [keyGet,start]⟩
  have space : ra.members.val.length + 1 ≤ Usize.max := by
    unfold DataRoom at data
    have := nodeLimit_room.1
    have := nodeLimit_large
    omega
  obtain ⟨idx, call, valid⟩ := spec_imp_exists (index_members_spec ra start rep rfl space)
  have trace := reserved_index_history data start wf rfl (by simp [start,zeros,hc])
  rw [call,spec_ok] at trace
  exact ⟨slots,idx,init,traceSlots,call,valid,by rw [hc]; exact trace⟩

theorem index_layouts {n : Nat} (room : 64 * n ≤ Usize.max) (small : word.val ≤ 8)
    (size : entry.val ≤ 4 * word.val) :
    n * entry.val < 2 ^ (Usize.numBits - 1) ∧ (2 * n + 1) * word.val < 2 ^ (Usize.numBits - 1) := by
  have index := words_layout room small
  refine ⟨?_,lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) index⟩
  apply lt_of_le_of_lt _ index
  refine (Nat.mul_le_mul_left _ size).trans ?_
  rw [← Nat.mul_assoc,Nat.mul_comm _ 4]
  exact Nat.mul_le_mul_right _ (Nat.le_max_right _ _)

theorem buffer_layouts (data : DataRoom rp ra) (small : word.val ≤ 8)
    (size : entry.val ≤ 4 * word.val) :
    ra.nodes.val.length * word.val < 2 ^ (Usize.numBits - 1) ∧
    ra.members.val.length * entry.val < 2 ^ (Usize.numBits - 1) ∧
    (2 * ra.members.val.length + 1) * word.val < 2 ^ (Usize.numBits - 1) := by
  unfold DataRoom at data
  have nodes := words_layout (n := ra.nodes.val.length) (by omega) small
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) nodes,
    index_layouts (by omega) small size⟩

/-- The first pass is allocation-free. If that pass stops, no buffer is requested. -/
def roomEvents (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (word entry : Usize) : List Event :=
  match okOpt (plan.room.count_items rp ra) with
  | some (.Ok _) => preparationEvents ra.nodes.val.length ra.members.val.length word.val entry.val
  | _ => []

/-- The different slot layout cannot affect even an intermediate member root.
This also covers a missing label and repeated annotations. -/
theorem same_member_roots {a b : eval.table.KeyTable}
    (left : KeyTableRep a (onTwo (memberAnnAt ra)))
    (right : KeyTableRep b (onTwo (memberAnnAt ra)))
    (d : Usize) (out : alloc.vec.Vec plan.occurrences.Root) (i : Usize) :
    plan.occurrences.indexed_roots_loop0 rp ra d a out i =
      plan.occurrences.indexed_roots_loop0 rp ra d b out i := by
  have body : plan.occurrences.indexed_roots_loop0.body rp ra d a =
      plan.occurrences.indexed_roots_loop0.body rp ra d b := by
    funext acc cursor
    simp only [plan.occurrences.indexed_roots_loop0.body,root_annotation_eq left,root_annotation_eq right]
  unfold plan.occurrences.indexed_roots_loop0
  rw [body]

/-- The granted lengths cover every push. The proof records both the actual
reservations and the loop histories, including member insertions that hit. -/
def Funded (host : eval.storage.Storage M) (state next : M)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) : Prop :=
  ∀ n, plan.room.count_items rp ra = ok (.Ok n) →
    ∃ s t sizes slots idx, ∃ count : Usize,
      count.val = 2 * ra.members.val.length + 1 ∧
      Backed host state s (alloc.vec.Vec.new Usize) ra.nodes.val.length 0#usize ∧
      Backed host s t (alloc.vec.Vec.new eval.table.KeyEntry) ra.members.val.length 0#usize ∧
      Backed host t next (alloc.vec.Vec.new Usize) count.val 0#usize ∧
      SizeTrace (alloc.vec.Vec.deref ra.nodes) sizes ∧ SlotTrace count slots ∧
      eval.table.KeyTable.try_empty_loop (alloc.vec.Vec.new Usize) count = ok slots ∧
      let start : eval.table.KeyTable := ⟨alloc.vec.Vec.new eval.table.KeyEntry,slots⟩
      eval.context.index_members ra start = ok idx ∧
      IndexTrace ra (fun _ k => k = count.val) start idx ∧
      KeyTableRep idx (onTwo (memberAnnAt ra)) ∧
      ∀ ordinary, eval.context.member_ann_table ra = ok ordinary →
        ∀ d out i, plan.occurrences.indexed_roots_loop0 rp ra d idx out i =
          plan.occurrences.indexed_roots_loop0 rp ra d ordinary out i

/-- A refusal must occur at the first ungranted request. Otherwise the checked
call agrees with the ordinary call, including an index stop after the last buffer. -/
def Checked (host : eval.storage.Storage M) (state : M)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (m : Machine) (live : M → List Event → Prop) (history : List Event)
    (ordinary : Result (core.result.Result Unit eval.storage.Stop))
    (out : core.result.Result eval.table.KeyTable eval.storage.Stop × M) : Prop :=
  (ordinary = ok (match out.1 with | .Ok _ => .Ok () | .Err e => .Err e) ∧
    live out.2 history ∧ Passed m history ∧ Funded host state out.2 rp ra ∧
    ∀ index, out.1 = .Ok index → KeyTableRep index (onTwo (memberAnnAt ra)) ∧
      ∃ other, eval.context.member_ann_table ra = ok other ∧ KeyTableRep other (onTwo (memberAnnAt ra))) ∨
  (out.1 = .Err .Refused ∧ ∃ bytes, ResourceFailureAt m history (.refused bytes))

structure CountingHost (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word entry : Usize) : Prop where
  width : m.bits = Usize.numBits
  small : word.val ≤ 8
  size : entry.val ≤ 4 * word.val
  words : FreshHost Usize host m live word
  entries : FreshHost eval.table.KeyEntry host m live entry

/-- Reserve the entries and the half-full slot array in order. Even on
refusal the prior grants remain part of the execution history. -/
theorem empty_index (physical : CountingHost host m live word entry)
    (here : live state prior) (passed : Passed m prior)
    (n : Usize) (room : 64 * n.val ≤ Usize.max) :
    ∃ (count : Usize) (slots : alloc.vec.Vec Usize), count.val = 2 * n.val + 1 ∧
      eval.table.KeyTable.try_empty_loop (alloc.vec.Vec.new Usize) count = ok slots ∧
      SlotTrace count slots ∧ slots.val = List.replicate count.val 0#usize ∧
      Supplied m (fun u history => live u history ∧ ∃ t,
        Backed host state t (alloc.vec.Vec.new eval.table.KeyEntry) n.val 0#usize ∧
        Backed host t u (alloc.vec.Vec.new Usize) count.val 0#usize)
        (prior ++ indexEvents n.val word.val entry.val)
        (eval.table.KeyTable.try_empty host n state) ⟨alloc.vec.Vec.new _,slots⟩ := by
  obtain ⟨twice,mul,twiceVal⟩ := spec_imp_exists
    (UScalar.mul_spec (x := 2#usize) (y := n) (by scalar_tac))
  obtain ⟨count,add,sum⟩ := usize_add_ok (x := twice) (y := 1#usize) (by scalar_tac)
  have size : count.val = 2 * n.val + 1 := by scalar_tac
  obtain ⟨slots,init,traceSlots,zeros⟩ := spec_imp_exists (clear_slots count)
  refine ⟨count,slots,size,init,traceSlots,zeros,?_⟩
  obtain ⟨entryFit,slotsFit⟩ := index_layouts room physical.small physical.size
  obtain ⟨⟨b,t,v⟩,hb,rfl,second⟩ := spec_imp_exists
    (fresh_reserve physical.entries n here passed physical.width (by rwa [physical.width]))
  unfold eval.table.KeyTable.try_empty indexEvents
  simp only [hb,bind_ok,uncurry]
  cases b with
  | Err reason =>
    obtain ⟨rfl,failure⟩ := second
    refine ⟨t,.inr ⟨?_,_,by rw [← List.append_assoc]; exact failure _⟩⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok _ =>
    obtain ⟨live2,passed2,back2⟩ := second
    obtain ⟨⟨c,u,v⟩,hc,rfl,third⟩ := spec_imp_exists
      (fresh_reserve physical.words count live2 passed2 physical.width (by rwa [physical.width,size]))
    simp only [mul,add,hc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    rw [← List.append_assoc,← size]
    cases c with
    | Err reason =>
      obtain ⟨rfl,failure⟩ := third
      refine ⟨u,.inr ⟨?_,_,by simpa using failure []⟩⟩
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok _ =>
      obtain ⟨alive,good,back3⟩ := third
      exact ⟨u,.inl ⟨by simp [init],⟨alive,t,back2,back3⟩,good⟩⟩

theorem try_room_spec (physical : CountingHost host m live word entry)
    (here : live state prior) (passed : Passed m prior)
    (h : ProgramRep rp P) (wf : WfProgram rp) (ann : AnnRep ra P A)
    (wa : WfAnnotations ra) (hp : P.Representable) :
    plan.room.try_index host rp ra state ⦃ r =>
      Checked host state rp ra m live (prior ++ roomEvents rp ra word entry) (plan.room.room rp ra) r ⦄ := by
  obtain ⟨k, largest, spec⟩ := items_spec h ra
  obtain ⟨r, hr, count⟩ := spec_imp_exists spec
  unfold plan.room.try_index roomEvents
  rw [hr,bind_ok,show okOpt (ok r) = some r from rfl]
  cases r with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, spec_ok, List.append_nil]
    exact .inl ⟨by simp [plan.room.room, hr, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], here, passed, by simp [Funded,hr,ok.injEq],by simp⟩
  | Ok n =>
    obtain ⟨eq, room⟩ := count
    obtain ⟨_, data⟩ := items_fit h wf hp largest (eq ▸ room)
    obtain ⟨nodesFit, entriesFit, slotsFit⟩ := buffer_layouts data physical.small physical.size
    obtain ⟨⟨a,s,v⟩, ha, rfl, first⟩ := spec_imp_exists
      (fresh_reserve physical.words (alloc.vec.Vec.len ra.nodes) here passed physical.width
        (by simpa [physical.width] using nodesFit))
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry,ha,preparationEvents]
    cases a with
    | Err reason =>
      obtain ⟨rfl, failure⟩ := first
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,bind_ok,spec_ok]
      exact .inr ⟨rfl,_,by simpa [List.append_assoc] using (failure
        (freshEvents ra.members.val.length entry.val ++
          freshEvents (2 * ra.members.val.length + 1) word.val))⟩
    | Ok u0 =>
      obtain ⟨live1, passed1, back1⟩ := first
      obtain ⟨sizes, hs, traceSizes, len, trees⟩ := spec_imp_exists
        (tree_sizes_trace (alloc.vec.Vec.deref ra.nodes) (by rw [deref_val]; exact wa.1))
      have roomMembers : 64 * (alloc.vec.Vec.len ra.members).val ≤ Usize.max := by
        unfold DataRoom at data
        change 64 * ra.members.val.length ≤ Usize.max
        omega
      obtain ⟨amount,slots,amountVal,init,traceSlots,zeros,u,status⟩ :=
        empty_index physical live1 passed1 (alloc.vec.Vec.len ra.members) roomMembers
      change amount.val = 2 * ra.members.val.length + 1 at amountVal
      rcases status with ⟨built,⟨live3,t,back2,back3⟩,passed3⟩ | ⟨denied,bytes,failed⟩
      · obtain ⟨other,idx,run,_,call,valid,traceIndex⟩ := checked_index data amount amountVal
        rw [init,ok.injEq] at run
        subst other
        have space : 2 * ra.members.val.length + 1 ≤ Usize.max := by
          rw [← amountVal]; scalar_tac
        rw [deref_val] at len trees
        have ev : Evidence ra P A (alloc.vec.Vec.deref sizes) :=
          ⟨ann, by rw [deref_val,len], by rw [deref_val]; exact trees⟩
        obtain ⟨index, hi, rep⟩ := spec_imp_exists (member_ann_table_spec ra (by omega))
        obtain ⟨r, ht, total⟩ := spec_imp_exists (count_trees_spec ev rep h n room)
        obtain ⟨r', ht', total'⟩ := spec_imp_exists (count_trees_spec ev valid h n room)
        have same := same_count total' total
        subst r'
        simp only [built,uncurry,call,ht',bind_ok,plan.room.room,hr,
          core.result.Result.Insts.CoreOpsTry.branch,hs,hi,ht]
        have funded : Funded host state u rp ra := by
          intro _ _
          refine ⟨s,t,sizes,slots,idx,amount,amountVal,by simpa using back1,
            by simpa using back2,back3,traceSizes,traceSlots,init,call,traceIndex,valid,?_⟩
          intro ordinary built
          rw [hi,ok.injEq] at built
          subst ordinary
          exact same_member_roots valid rep
        cases r <;>
          simp [bind_ok,spec_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] <;>
          refine .inl ⟨rfl,by simpa [List.append_assoc,indexEvents,amountVal] using live3,
            by simpa [List.append_assoc,indexEvents,amountVal] using passed3,funded,?_⟩
        all_goals intro ix found; cases found
        exact ⟨valid,index,hi,rep⟩

      · simp [hs,denied,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,bind_ok,spec_ok]
        exact .inr ⟨rfl,bytes,by simpa [List.append_assoc,indexEvents] using failed⟩

end Lemma.Link.PlanRoom
