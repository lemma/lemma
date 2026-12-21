module
public import Proofs.ExecutionPath
public import Proofs.Machine.RootBatch
public import Proofs.Machine.Roots
public import Proofs.Memo.Denial

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Bytes

variable {M : Type} {host : storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word cell chunk : Usize} {available headers : Nat}

/-- The guarded loop doubles only sizes that are too small. Under the
room bound neither saturation nor a zero index is reachable. -/
theorem root_slots_spec (slots count : Usize) (positive : 0 < slots.val)
    (room : 4 * count.val ≤ Usize.max) :
    heap.root_slots slots count ⦃ r => r.val = rootSlots slots.val count.val ⦄ := by
  unfold heap.root_slots
  have pos : slots > 0#usize := positive
  simp only [massert,pos,ite_true,bind_ok]
  unfold heap.root_slots_loop
  apply loop.spec_decr_nat
    (measure := fun s : Usize => 2 * count.val - s.val)
    (inv := fun s => 0 < s.val ∧ rootSlots s.val count.val = rootSlots slots.val count.val)
  · rintro s ⟨hs,same⟩
    unfold heap.root_slots_loop.body
    obtain ⟨half,div,hq⟩ := UScalar.div_spec s (y := 2#usize) (by simp)
    have halfEq : half.val = s.val / 2 := hq
    rw [div,bind_ok]
    by_cases small : count > half
    · have lt : s.val / 2 < count.val := by
        rw [← halfEq]
        exact small
      have below : s < core.num.Usize.MAX := by
        have mx : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
        change s.val < core.num.Usize.MAX.val
        omega
      obtain ⟨next,call,eq⟩ := spec_imp_exists (grown_count_spec s)
      rw [grownSlots_of_le (by omega)] at eq
      rw [rootSlots,ite_eq_left ⟨hs,lt⟩] at same
      simp only [small,below,ite_true,call,bind_ok,spec_ok]
      exact ⟨⟨by omega,by rwa [eq]⟩,by omega⟩
    · have enough : 2 * count.val ≤ s.val := by
        have : ¬ half.val < count.val := small
        omega
      rw [Lemma.Machine.root_slots_final enough] at same
      simp only [small,ite_false,spec_ok]
      exact same
  · exact ⟨positive,rfl⟩

/-- Each observation includes earlier successful requests, even if the
host granted additional capacity. The logical heap remains unchanged. -/
structure RootBacking (host : storage.Storage M) (state next : M) (h : heap.Heap)
    (count : Nat) (available headers capacity : Nat) : Prop where
  reserved : ∃ t u, ∃ a b c : Usize, a.val = available ∧ b.val = headers ∧ c.val = capacity ∧
    Backed host state t h.cells count a ∧ Backed host t u h.args 1 b ∧
    Backed host u next h.index.slots (rootSlots h.index.slots.val.length count) c

/-- Physical observations at the three successive calls. The stride
bounds are checked against the Rust layouts at compile time. -/
structure RootBuffers where
  cell : Usize
  word : Usize
  chunk : Usize
  available : Nat
  headers : Nat
  capacity : Nat
  cellSize : cell.val ≤ 96
  wordSize : word.val ≤ 8
  chunkSize : chunk.val ≤ 24

def RootBuffers.events (b : RootBuffers) (h : heap.Heap) (members : Nat) : List Event :=
  rootHeapStorage b.available b.headers b.capacity b.cell.val b.chunk.val b.word.val
    h.cells.val.length members h.index.slots.val.length

structure RootBuffers.At (b : RootBuffers) (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (state : M) (prior : List Event)
    (h : heap.Heap) (members : Nat) : Prop where
  backed : h.index.slots.val.length ≤ b.capacity
  cells : AtCapacity b.available host m live b.cell state prior h.cells (h.cells.val.length + members)
  args : ∀ t, live t (prior ++ appendEvents b.available b.cell.val (h.cells.val.length + members)) →
    AtCapacity b.headers host m live b.chunk t
      (prior ++ appendEvents b.available b.cell.val (h.cells.val.length + members)) h.args 0
  index :
    let history := prior ++ appendEvents b.available b.cell.val (h.cells.val.length + members) ++
      appendEvents b.headers b.chunk.val 0
    ∀ u, live u history → AtCapacity b.capacity host m live b.word u history h.index.slots
      (rootSlots h.index.slots.val.length (h.cells.val.length + members + 1) - 1)

theorem root_space_checked {h : heap.Heap} {n : Usize} {capacity : Nat}
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (agree : IndexAgrees h)
    (room : 4 * (h.cells.val.length + n.val + 1) ≤ Usize.max)
    (cells : AtCapacity available host m live cell state prior h.cells (h.cells.val.length + n.val))
    (args : ∀ t, live t (prior ++ appendEvents available cell.val (h.cells.val.length + n.val)) →
      AtCapacity headers host m live chunk t
        (prior ++ appendEvents available cell.val (h.cells.val.length + n.val)) h.args 0)
    (index :
      let history := prior ++ appendEvents available cell.val
        (h.cells.val.length + n.val) ++ appendEvents headers chunk.val 0
      ∀ u, live u history → AtCapacity capacity host m live word u history h.index.slots
        (rootSlots h.index.slots.val.length (h.cells.val.length + n.val + 1) - 1)) :
    let count := h.cells.val.length + n.val + 1
    let history := prior ++ rootHeapStorage available headers capacity cell.val chunk.val word.val
      h.cells.val.length n.val h.index.slots.val.length
    h.try_root_space host n state ⦃ r => r.2.1 = h ∧ match r.1 with
      | .Err reason => GrowthStop m history reason
      | .Ok _ => live r.2.2 history ∧ Passed m history ∧
        RootBacking host state r.2.2 h count available headers capacity ⦄ := by
  dsimp only
  unfold heap.Heap.try_root_space rootHeapStorage
  have add := Usize.checked_add_bv_spec h.cells.len n
  cases inc : h.cells.len.checked_add n <;> rw [inc] at add
  · change Usize.max < h.cells.val.length + n.val at add
    omega
  rename_i last
  have num : last.val = h.cells.val.length + n.val := add.2.1
  have small : last.val < Usize.max := by omega
  have space : AtCapacity available host m live cell state prior h.cells last.val := by
    rwa [num]
  obtain ⟨⟨decision,t,v⟩,reserve,same,status⟩ :=
    spec_imp_exists (AtCapacity.reserve_at (index := last) space here passed width small)
  change v = h.cells at same
  subst v
  rw [num] at status
  simp only [lift_ok,inc,bind_ok,reserve,uncurry,← List.append_assoc]
  cases decision with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,-List.append_assoc]
    exact (growthStop_of status.1 (status.2 _)).extend _
  | Ok =>
    obtain ⟨alive,pass,cap,cellEq,cellBack⟩ := status
    obtain ⟨⟨decision,u,v⟩,reserveArg,same,status⟩ := spec_imp_exists
      (AtCapacity.reserve_at (index := 0#usize) (args t alive) alive pass width (by scalar_tac))
    change v = h.args at same
    subst v
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,reserveArg,uncurry]
    cases decision with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,-List.append_assoc]
      exact growthStop_of status.1 (status.2 _)
    | Ok =>
      obtain ⟨liveArg,passArg,header,headEq,headBack⟩ := status
      obtain ⟨count,incCount,hc⟩ := usize_add_ok (x := last) (y := 1#usize) (by scalar_tac)
      have countEq : count.val = h.cells.val.length + n.val + 1 := by scalar_tac
      obtain ⟨size,computed,hs⟩ := spec_imp_exists
        (root_slots_spec h.index.slots.len count (by
          have := agree.1
          simp
          omega) (by omega))
      rw [alloc.vec.Vec.len_val,alloc.vec.Vec.length,countEq] at hs
      have capacityAt := index u liveArg
      rw [← hs] at capacityAt
      obtain ⟨⟨decision,w,v⟩,reserveIndex,same,status⟩ := spec_imp_exists
        (AtCapacity.reserve_count (count := size) capacityAt liveArg passArg width)
      change v = h.index.slots at same
      subst v
      rw [hs] at status
      simp only [incCount,bind_ok,computed,reserveIndex,uncurry,spec_ok]
      refine ⟨trivial,?_⟩
      cases decision with
      | Err reason => exact growthStop_of status.1 (by simpa using status.2 [])
      | Ok =>
        obtain ⟨alive,passed,c,eq,back⟩ := status
        exact ⟨alive,passed,⟨t,u,cap,header,c,cellEq,headEq,eq,cellBack,headBack,back⟩⟩

open Lemma.Machine in
/-- The runtime may intern paths that were never used in a supplied entry.
The two incoming vectors already exist, so even these paths are accounted
for without assuming that each of them occurs in the semantic request. -/
theorem RequestPaths.reserve_roots {h : heap.Heap} (before : RequestPaths h)
    {ctx : context.Ctx} {c : Ctx} (rep : CtxRep ctx h c) (setup : Setup c c.ann)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (input : 4 * h.cells.val.length < 2 ^ (m.bits - 1))
    (members : 4 * rootMembers c < 2 ^ (m.bits - 1))
    {b : RootBuffers} (physical : b.At host m live state prior h (rootMembers c)) :
    let count := h.cells.val.length + rootMembers c + 1
    let history := prior ++ b.events h (rootMembers c)
    ∃ n, ctx.root_count = ok n ∧ n.val = rootMembers c ∧
      (ctx.root_places_in h (alloc.vec.Vec.new outcome.Place) ⦃ r =>
        r.1.val.length = rootMembers c ∧ r.2.cells.val.length = count ∧
        r.2.args.val.length = 1 ∧
        r.2.index.slots.val.length = rootSlots h.index.slots.val.length count ⦄) ∧
      h.try_root_space host n state ⦃ r => r.2.1 = h ∧ match r.1 with
        | .Err reason => GrowthStop m history reason
        | .Ok _ => live r.2.2 history ∧ Passed m history ∧
          RootBacking host state r.2.2 h count b.available b.headers b.capacity ⦄ := by
  have room : 4 * (h.cells.val.length + rootMembers c + 1) ≤ Usize.max := by
    have lim : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
    have bits : m.bits = 32 ∨ m.bits = 64 := by
      rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
      exact System.Platform.numBits_eq
    rcases bits with eq | eq <;> rw [eq] at input members lim <;> omega
  obtain ⟨n,read,eq⟩ := root_count_spec rep setup.planned.htyped.1
  refine ⟨n,read,eq,before.root_places rep setup room,?_⟩
  have step := root_space_checked (host := host) (n := n) (cell := b.cell)
    (word := b.word) (chunk := b.chunk) (available := b.available) (headers := b.headers)
    (capacity := b.capacity) width here passed before.valid.inv.index
  rw [eq] at step
  exact step room physical.cells physical.args physical.index

theorem RequestPaths.small {h : heap.Heap} (before : RequestPaths h) : CellsSmall h := by
  intro cell member
  rcases before.paths cell member with rfl | ⟨parent,segment,rfl⟩ <;> trivial

open Lemma.Machine in
/-- The runtime can reserve directly against the physical footprint,
including all input paths that did not become request entries. -/
theorem RequestPaths.roots_granted_for {h : heap.Heap} (before : RequestPaths h)
    {ctx : context.Ctx} {c : Ctx} (rep : CtxRep ctx h c)
    (setup : Setup c c.ann)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (room : (h.cells.val.length + rootMembers c + 1) * 96 < 2 ^ (m.bits - 1))
    {b : RootBuffers} (physical : b.At host m live state prior h (rootMembers c))
    (grants : Granted (m.after prior) (b.events h (rootMembers c))) :
    let history := prior ++ b.events h (rootMembers c)
    ∃ n next, ctx.root_count = ok n ∧ n.val = rootMembers c ∧
      h.try_root_space host n state = ok (.Ok (),h,next) ∧ live next history ∧ Passed m history ∧
      RootBacking host state next h (h.cells.val.length + rootMembers c + 1)
        b.available b.headers b.capacity := by
  obtain ⟨n,get,eq,_,step⟩ :=
    before.reserve_roots rep setup width here passed (by omega) (by omega) physical
  obtain ⟨⟨decision,after,next⟩,call,same,result⟩ := spec_imp_exists step
  change after = h at same
  subst after
  cases decision with
  | Ok u =>
    cases u
    exact ⟨n,next,get,eq,call,result⟩
  | Err reason =>
    have fits : Addressable m.bits (b.events h (rootMembers c)) :=
      root_heap_layout_for (c := c) (bits := m.bits) (paths := h.cells.val.length) room
        b.cellSize b.chunkSize b.wordSize
        b.available b.headers b.capacity _ (Nat.zero_lt_of_lt before.valid.inv.index.1)
        physical.backed
    have failed : GrowthStop m (prior ++ b.events h (rootMembers c)) reason := result
    obtain ⟨_,prefixEvents,bytes,rest,split,denied⟩ := failed.denied passed fits
    have yes : m.grants (prior ++ prefixEvents) bytes = true := grants _ _ _ split
    simp [yes] at denied

open Lemma.Machine in
/-- For an encoded request the evaluation work bound covers all three
buffers. A grant is required only at requests following the caller's
history, including any successful reservations from earlier phases. -/
theorem RequestPaths.roots_granted {h : heap.Heap} (before : RequestPaths h)
    {ctx : context.Ctx} {c : Ctx} {E : List Entry} (rep : CtxRep ctx h c)
    (setup : Setup c c.ann) (law : EvalLaw c E)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (paths : h.cells.val.length ≤ c.requestPaths) (work : 64 * machineWork c E < 2 ^ m.bits)
    {b : RootBuffers} (physical : b.At host m live state prior h (rootMembers c))
    (grants : Granted (m.after prior) (b.events h (rootMembers c))) :
    let history := prior ++ b.events h (rootMembers c)
    ∃ n next, ctx.root_count = ok n ∧ n.val = rootMembers c ∧
      h.try_root_space host n state = ok (.Ok (),h,next) ∧ live next history ∧ Passed m history ∧
      RootBacking host state next h (h.cells.val.length + rootMembers c + 1)
        b.available b.headers b.capacity := by
  exact before.roots_granted_for rep setup width here passed
    (root_return_room setup law width work paths).1 physical grants

end Lemma.Ir.Execution
