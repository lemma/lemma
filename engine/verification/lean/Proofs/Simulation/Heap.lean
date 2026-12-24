module
public import Proofs.Simulation.Storage
public import Proofs.ExecutionStatedRange
public import Proofs.ExecutionSourceRange
public import Proofs.ExecutionShapeSource

/-! The heap calls that ask the host, next to the direct calls that put a cell in the heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir.Execution Lemma.Link.PlanRoom Lemma.Proofs
open Lemma.Link Lemma

namespace Lemma.Simulation

open Lemma.eval Lemma.Link.HeapSpec

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

/-- The heap with room for one more cell in its index. -/
def spaced (h : heap.Heap) : Result heap.Heap := do
  let n ← h.cells.len + 1#usize
  let half ← h.index.slots.len / 2#usize
  if n > half then h.grow else ok h

theorem half_ok (n : Usize) : ∃ half, n / 2#usize = ok half := by
  obtain ⟨half,run,_⟩ := UScalar.div_spec n (y := 2#usize) (by simp)
  exact ⟨half,run⟩

theorem grown_ok (n : Usize) : ∃ count, storage.grown_count n = ok count := by
  obtain ⟨count,run,_⟩ := spec_imp_exists (Lemma.Bytes.grown_count_spec n)
  exact ⟨count,run⟩

theorem cell_space_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap) :
    Sim m live prior (h.try_cell_space host state)
      (Std.bind (spaced h) fun h =>
        ok ((core.result.Result.Ok () : core.result.Result Unit storage.Stop),h,())) := by
  unfold heap.Heap.try_cell_space heap.Heap.try_reserve_cell spaced
  simp only [Std.bind_assoc]
  refine Sim.reserve_index here paid ?_ (fun history s paid here => ?_) (by refused)
  · intro full d run
    obtain ⟨_,step,_⟩ := (bind_eq_ok ..).mp run
    exact next_full (by simpa using full) _ step
  simp only [uncurry,branch_ok,bind_ok,Std.bind_assoc]
  refine Sim.pure fun n _ => Sim.pure fun half _ => ?_
  by_cases more : n > half
  · simp only [more,ite_true,Std.bind_assoc]
    refine Sim.left (grown_ok _) fun count _ => ?_
    refine Sim.reserve here paid (fun history s paid here => ?_) (by refused)
    simp only [uncurry,branch_ok,bind_ok,ite_true,decide_true]
    refine Sim.pure fun h _ => ?_
    returned
  · simp only [more,ite_false,bind_ok,uncurry,branch_ok,decide_false,Bool.false_eq_true]
    returned

theorem insert_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (d : heap.Draft) :
    Sim m live prior (h.try_insert_new host d state)
      (Std.bind (Std.bind (spaced h) fun h => h.insert_new d) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) := by
  unfold heap.Heap.try_insert_new
  refine Sim.assoc (Sim.bind_checked (cell_space_ends paid here h)
    (fun history a e paid same => ?_) (by rintro G ⟨a,h,s⟩; stopped))
  obtain ⟨a,h,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,rfl,here⟩ := same
  simp only [uncurry,branch_ok,bind_ok]
  refine Sim.pure fun r _ => ?_
  returned

theorem intern_eq (h : heap.Heap) (d : heap.Draft) :
    h.intern d = Std.bind (h.find d) fun o => match o with
      | none => Std.bind (spaced h) fun h => h.insert_new d
      | some id => ok (id,h) := by
  unfold heap.Heap.intern spaced
  congr 1
  funext o
  cases o with
  | some => rfl
  | none => simp only [Std.bind_assoc]

/-- A range that does not fit in the last chunk needs a free index for a new chunk. -/
theorem put_full {T : Type} (inst : core.marker.Copy T)
    {chunks : alloc.vec.Vec (alloc.vec.Vec T)} {count : Usize} {left right : Slice T}
    (size : count.val = left.val.length + right.val.length)
    (fresh : ¬ ∃ last, UsesTail chunks count last) (full : chunks.val.length = Usize.max)
    (r) : heap.put inst chunks left right ≠ ok r := by
  intro run
  unfold heap.put at run
  obtain ⟨n,sum,run⟩ := (bind_eq_ok ..).mp run
  obtain rfl : n = count := by
    apply UScalar.eq_of_val_eq
    have := (usize_add_eq_ok.mp sum).2
    simp only [Slice.len_val,Slice.length] at this
    omega
  obtain ⟨old,check,yes⟩ := spec_imp_exists (fits_tail_spec chunks.deref n)
  rw [deref_val] at yes
  obtain rfl : old = false := Bool.eq_false_iff.mpr fun same => fresh (yes.mp same)
  simp only [check,bind_ok,Bool.false_eq_true,ite_false] at run
  obtain ⟨_,push,_⟩ := (bind_eq_ok ..).mp run
  exact push_full full _ _ push

/-- The direct insertion returns only when the payload has a free index for its range. -/
def Needs (h : heap.Heap) (d : heap.Draft) {T : Type} (region : heap.Heap → alloc.vec.Vec (alloc.vec.Vec T)) (count : Usize) : Prop :=
  (¬ ∃ last, UsesTail (region h) count last) → (region h).val.length = Usize.max →
    ∀ r, h.insert_new d ≠ ok r

theorem instance_needs (h : heap.Heap) (a b : Usize) (ts : Slice heap.Arg) :
    Needs h (.Instance a b ts) heap.Heap.args ts.len := by
  intro fresh full r run
  unfold heap.Heap.insert_new at run
  obtain ⟨_,place,_⟩ := (bind_eq_ok ..).mp run
  simp only [heap.Heap.place,lift_ok,bind_ok] at place
  obtain ⟨_,put,_⟩ := (bind_eq_ok ..).mp place
  exact put_full _ (by simp) fresh full _ put

theorem subject_needs (h : heap.Heap) (a : Usize) (b : Option Usize) (ts : Slice heap.Enclosing) :
    Needs h (.Subject a b ts) heap.Heap.enclosings ts.len := by
  intro fresh full r run
  unfold heap.Heap.insert_new at run
  obtain ⟨_,place,_⟩ := (bind_eq_ok ..).mp run
  simp only [heap.Heap.place,lift_ok,bind_ok] at place
  obtain ⟨_,put,_⟩ := (bind_eq_ok ..).mp place
  exact put_full _ (by simp) fresh full _ put

theorem source_needs (h : heap.Heap) (ts : Slice Usize) (missing : ¬ SourceSuffix h.ids.val ts.val) :
    Needs h (.Violation ts) heap.Heap.ids ts.len := by
  intro fresh full r run
  unfold heap.Heap.insert_new at run
  obtain ⟨_,place,_⟩ := (bind_eq_ok ..).mp run
  simp only [heap.Heap.place,((put_sources_cases h.ids ts).resolve_left fun h => missing h.1).2]
    at place
  obtain ⟨_,put,_⟩ := (bind_eq_ok ..).mp place
  exact put_full _ (by simp) fresh full _ put

theorem spaced_only {h ready : heap.Heap} (run : spaced h = ok ready) :
    ∃ i, ready = {h with index := i} := by
  unfold spaced at run
  obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
  split at run
  · exact grow_index_only run
  · cases ok_injective run
    exact ⟨_,rfl⟩

theorem bare_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (d : heap.Draft) :
    Sim m live prior (h.try_bare host d state)
      (Std.bind (h.intern d) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) := by
  rw [intern_eq]
  unfold heap.Heap.try_bare
  refine Sim.assoc (Sim.pure fun o _ => ?_)
  cases o with
  | some id => simp only [bind_ok]; returned
  | none =>
    cases d
    case Instance a b args =>
      dsimp only
      split
      next zero =>
        refine Sim.reserve_index here paid ?_ (fun history s paid here => ?_) (by refused)
        · intro full
          have : h.args.len.val = 0 := by rw [zero]; rfl
          have : 0 < Usize.max := by scalar_tac
          omega
        · simp only [uncurry,branch_ok,bind_ok]
          exact insert_ends paid here h _
      next nonzero =>
        obtain ⟨i,sub,iv⟩ := usize_sub_ok (x := h.args.len) (y := 1#usize) (by scalar_tac)
        have num : i.val = h.args.val.length - 1 := by scalar_tac
        have inside : i.val < h.args.val.length := by scalar_tac
        have hv : h.args.val[i.val]? = some h.args.val[i.val] := List.getElem?_eq_getElem inside
        simp only [sub,bind_ok,vec_index_ok hv]
        split
        next long =>
          refine Sim.reserve_index here paid ?_ (fun history s paid here => ?_) (by refused)
          · intro full d run
            obtain ⟨r,run,_⟩ := (bind_eq_ok ..).mp run
            obtain ⟨ready,space,run⟩ := (bind_eq_ok ..).mp run
            obtain ⟨_,rfl⟩ := spaced_only space
            refine instance_needs _ _ _ _ ?_ (by simpa using full) r run
            rintro ⟨last,atEnd,fits⟩
            simp only [← num,hv,Option.some.injEq] at atEnd
            subst atEnd
            unfold fitsTail at fits
            have big : heap.CHUNK.val < h.args.val[i.val].len.val := long
            rw [chunk_val,alloc.vec.Vec.len_val] at big
            simp only [alloc.vec.Vec.length] at big
            omega
          · simp only [uncurry,branch_ok,bind_ok]
            exact insert_ends paid here h _
        · exact insert_ends paid here h _
    all_goals exact insert_ends paid here h _

/-- A step of the checked run alone, with the events that it wrote. -/
theorem Sim.wrote {γ δ ε : Type} [Paired M γ δ] [Stopping γ] {x : Result ε} {a : ε}
    {k : ε → Result γ} {y : Result δ} {writes : List Event} (call : x = ok a)
    (next : Sim m live (prior ++ writes) (k a) y) : Sim m live prior (Std.bind x k) y := by
  intro d run
  obtain ⟨c,rest,ended⟩ := next d run
  exact ⟨c,by rw [call,bind_ok]; exact rest,ended.extend⟩

/-- A call of which the direct value is known. -/
theorem Sim.known {α β γ δ : Type} [Paired M α β] [Stopping α] [Paired M γ δ] [Stopping γ]
    {x : Result α} {b : β} {k : α → Result γ} {y : Result δ} (first : Sim m live prior x (ok b))
    (next : ∀ (history : List Event) a, Passed m history →
      Paired.rel (fun s => live s history) a b → Sim m live history (k a) y)
    (stops : ∀ (G : storage.Stop → Prop) a, Stopping.stop G a →
      ∃ c, k a = .ok c ∧ Stopping.stop G c) : Sim m live prior (Std.bind x k) y := by
  intro d run
  obtain ⟨a,checked,writes,⟨passed,same⟩ | stop⟩ := first b rfl
  · obtain ⟨c,call,ended⟩ := next _ a passed same d run
    exact ⟨c,by rw [checked,bind_ok]; exact call,ended.extend⟩
  · obtain ⟨c,call,kept⟩ := stops _ a stop
    exact ⟨c,by rw [checked,bind_ok]; exact call,writes,.inr kept⟩

/-- A step of the checked run alone, which stops. -/
theorem Sim.halted {γ δ ε : Type} [Paired M γ δ] [Stopping γ] {x : Result ε} {a : ε}
    {k : ε → Result γ} {y : Result δ} {writes : List Event} (call : x = ok a)
    (stop : ∃ c, k a = ok c ∧ Stopping.stop (GrowthStop m (prior ++ writes)) c) :
    Sim m live prior (Std.bind x k) y := by
  intro d _
  obtain ⟨c,rest,held⟩ := stop
  exact ⟨c,by rw [call,bind_ok]; exact rest,writes,.inr held⟩

theorem reserve_index_eq {T : Type} (s : M) (cells : alloc.vec.Vec T) (index : Usize)
    (room : index.val < Usize.max) : ∃ count, storage.reserve_index host s cells index =
      storage.reserve host s cells count := by
  have h := Usize.checked_add_bv_spec index 1#usize
  cases add : index.checked_add 1#usize with
  | none => rw [add] at h; scalar_tac
  | some count =>
    refine ⟨count,?_⟩
    simp only [storage.reserve_index,storage.reserve_index_for,storage.reserve,lift,add]
    exact bind_ok _ _

/-- The room for a range: in the last chunk, or in a new one. The chunks stay as they were. -/
theorem chunk_ends {T : Type} [Grows host m live T] [Grows host m live (alloc.vec.Vec T)]
    (paid : Passed m prior) (here : live state prior) (chunks : alloc.vec.Vec (alloc.vec.Vec T))
    (count : Usize)
    (room : (¬ ∃ last, UsesTail chunks count last) → chunks.val.length < Usize.max) :
    ∃ out next writes, heap.try_chunk host chunks count state = ok (out,chunks,next) ∧
      ((live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧ (out = .Ok none ∨
          out = .Ok (some (alloc.vec.Vec.new T)) ∧ ¬ ∃ last, UsesTail chunks count last)) ∨
        ∃ reason, out = .Err reason ∧ GrowthStop m (prior ++ writes) reason) := by
  obtain ⟨hit,check,correct⟩ := spec_imp_exists (fits_tail_spec chunks.deref count)
  rw [deref_val] at correct
  unfold heap.try_chunk
  simp only [check,bind_ok]
  cases hit with
  | true =>
    obtain ⟨last,hv,hf⟩ := correct.mp rfl
    have inside := (List.getElem?_eq_some_iff.mp hv).1
    obtain ⟨i,index,eq⟩ := usize_sub_ok (x := chunks.len) (y := 1#usize) (by scalar_tac)
    have il : i.val = chunks.val.length - 1 := by scalar_tac
    have atLast : chunks.val[i.val]? = some last := by rw [il]; exact hv
    have keep : alloc.vec.Vec.set chunks i last = chunks := by
      apply vec_eq_of_val
      rw [alloc.vec.Vec.set_val_eq]
      apply List.ext_getElem?
      intro j
      rw [getElem?_set_eq _ (by omega)]
      split
      · next h => rw [← h,atLast]
      · rfl
    have max := chunk_le_max
    unfold fitsTail at hf
    obtain ⟨size,add,_⟩ := usize_add_ok (x := last.len) (y := count) (by
      have le : count.val ≤ Usize.max := by scalar_tac
      rw [alloc.vec.Vec.len_val,alloc.vec.Vec.length]
      omega)
    simp only [ite_true,index,bind_ok,vec_index_mut_ok atLast,uncurry,add]
    obtain ⟨out,next,writes,call,⟨rfl,alive,passed⟩ | ⟨reason,rfl,stop⟩⟩ :=
      reserve_ends (host := host) here paid last size
    · refine ⟨_,next,writes,?_,.inl ⟨alive,passed,.inl rfl⟩⟩
      simp only [call,bind_ok,uncurry,branch_ok,keep]
    · refine ⟨_,next,writes,?_,.inr ⟨reason,rfl,stop⟩⟩
      simp only [call,bind_ok,uncurry,branch_err,from_residual,keep]
  | false =>
    have fresh : ¬ ∃ last, UsesTail chunks count last :=
      fun would => Bool.false_ne_true (correct.mpr would)
    obtain ⟨n,same⟩ := reserve_index_eq (host := host) state chunks chunks.len
      (by simpa using room fresh)
    simp only [Bool.false_eq_true,ite_false,same]
    obtain ⟨out,next,writes,call,⟨rfl,alive,passed⟩ | ⟨reason,rfl,stop⟩⟩ :=
      reserve_ends (host := host) here paid chunks n
    case inr =>
      refine ⟨_,next,writes,?_,.inr ⟨reason,rfl,stop⟩⟩
      simp only [call,bind_ok,uncurry,branch_err,from_residual]
    simp only [call,bind_ok,uncurry,branch_ok]
    obtain ⟨out,next,more,call,⟨rfl,alive,passed⟩ | ⟨reason,rfl,stop⟩⟩ :=
      reserve_ends (host := host) alive passed (alloc.vec.Vec.new T) count
    · refine ⟨_,next,writes ++ more,?_,.inl ⟨by simpa using alive,by simpa using passed,
        .inr ⟨rfl,fresh⟩⟩⟩
      simp only [call,bind_ok,uncurry,branch_ok]
    · refine ⟨_,next,writes ++ more,?_,.inr ⟨reason,rfl,by simpa using stop⟩⟩
      simp only [call,bind_ok,uncurry,branch_err,from_residual]

theorem payload_ends {T : Type} [Grows host m live T] [Grows host m live (alloc.vec.Vec T)]
    {ops : heap.Payload T} {region : heap.Heap → alloc.vec.Vec (alloc.vec.Vec T)}
    {d : heap.Draft} {count : Usize} {h : heap.Heap}
    (law : PayloadLaw ops region d count (region h))
    (needs : ∀ ready, region ready = region h → Needs ready d region count)
    (paid : Passed m prior) (here : live state prior) :
    Sim m live prior (h.try_payload ops host d count state)
      (Std.bind (h.intern d) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) := by
  rw [intern_eq]
  unfold heap.Heap.try_payload
  refine Sim.assoc (Sim.pure fun o _ => ?_)
  cases o with
  | some id => simp only [bind_ok]; returned
  | none =>
  have kept : ∀ {ready}, spaced h = ok ready → region ready = region h := by
    intro ready space
    obtain ⟨_,rfl⟩ := spaced_only space
    exact law.kept ..
  by_cases room : (¬ ∃ last, UsesTail (region h) count last) → (region h).val.length < Usize.max
  case neg =>
    rw [Classical.not_imp] at room
    obtain ⟨fresh,over⟩ := room
    have full : (region h).val.length = Usize.max := by have := (region h).property; omega
    intro value run
    obtain ⟨r,insert,_⟩ := (bind_eq_ok ..).mp run
    obtain ⟨ready,space,insert⟩ := (bind_eq_ok ..).mp insert
    have same := kept space
    exact absurd insert (needs ready same (by rwa [same]) (by rwa [same]) r)
  obtain ⟨out,next,writes,call,⟨alive,passed,made⟩ | ⟨reason,rfl,stop⟩⟩ :=
    chunk_ends (host := host) paid here (region h) count room
  case inr =>
    refine Sim.halted (writes := writes) (law.prepare call) ?_
    revert stop
    generalize GrowthStop m (prior ++ writes) = G
    intro holds
    simp only [uncurry,branch_err,bind_ok,from_residual]
    refine ⟨_,rfl,?_⟩
    simp only [Stopping.stop,or_false]
    exact ⟨_,rfl,holds⟩
  refine Sim.wrote (writes := writes) (law.prepare call) ?_
  have fresh : ∀ ready, spaced h = ok ready → (¬ ∃ last, UsesTail (region h) count last) →
      ∃ out, ops.publish ready (alloc.vec.Vec.new T) = ok out ∧
        out.insert_new d = ready.insert_new d := by
    intro ready space fresh
    have same := kept space
    obtain ⟨rows,push,_⟩ := spec_imp_exists (alloc.vec.Vec.push_spec (region ready)
      (alloc.vec.Vec.new T) (by rw [same]; exact room fresh))
    exact law.publish same (by rwa [same]) (by rw [same]; exact room fresh) push
  -- the space is made, and then the range is published
  have go : ∀ buffer, (∀ ready, spaced h = ok ready → ∃ out : heap.Heap,
      (match buffer with
        | none => ok ready
        | some row => ops.publish ready row) = ok out ∧ out.insert_new d = ready.insert_new d) →
      out = .Ok buffer →
      Sim m live (prior ++ writes)
        (Std.bind (h.try_cell_space host next) (uncurry fun r1 => uncurry fun self2 host2 => do
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue _ => do
            let self3 ← match buffer with
              | none => ok self2
              | some row => ops.publish self2 row
            Std.bind (self3.insert_new d) (uncurry fun i self4 =>
              ok ((core.result.Result.Ok i : core.result.Result Usize storage.Stop),self4,host2))
          | .Break residual => do
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame storage.Stop) residual
            ok (r2,self2,host2)))
        (Std.bind (Std.bind (spaced h) fun h => h.insert_new d) fun r =>
          ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) := by
    intro buffer publish _
    refine Sim.assoc ?_
    by_cases made : ∃ ready, spaced h = ok ready
    case neg =>
      intro d run
      obtain ⟨ready,space,_⟩ := (bind_eq_ok ..).mp run
      exact absurd ⟨ready,space⟩ made
    obtain ⟨ready,space⟩ := made
    obtain ⟨out,published,insert⟩ := publish ready space
    have := cell_space_ends (host := host) passed alive h
    rw [space] at this
    rw [bind_ok] at this
    rw [space,bind_ok]
    refine Sim.known this (fun history a paid same => ?_) (by rintro G ⟨a,h,s⟩; stopped)
    obtain ⟨a,h',s⟩ := a
    simp only [Paired.rel] at same
    obtain ⟨rfl,rfl,here⟩ := same
    simp only [uncurry,branch_ok,bind_ok]
    refine Sim.of_eq (y := Std.bind (out.insert_new d) fun r =>
      ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) ?_
      (x := Std.bind (out.insert_new d) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,s))
      (by cases buffer <;> (dsimp only at published ⊢; rw [published,bind_ok]; rfl)) (by rw [insert])
    refine Sim.pure fun r _ => ?_
    returned
  rcases made with rfl | ⟨rfl,new⟩
  · simp only [uncurry,branch_ok,bind_ok]
    exact Sim.of_eq (go none (fun ready _ => ⟨ready,rfl,rfl⟩) rfl) (by simp only [bind_ok]; rfl) rfl
  · simp only [uncurry,branch_ok,bind_ok]
    exact go (some _) (fun ready space => fresh ready space new) rfl

theorem instance_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (a b : Usize) (ts : Slice heap.Arg) :
    Sim m live prior (h.try_instance host a b ts state)
      (Std.bind (h.intern (.Instance a b ts)) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  payload_ends (instance_payload a b ts) (fun ready _ => instance_needs ready a b ts) paid here

theorem subject_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (a : Usize) (b : Option Usize) (ts : Slice heap.Enclosing) :
    Sim m live prior (h.try_subject host a b ts state)
      (Std.bind (h.intern (.Subject a b ts)) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  payload_ends (subject_payload a b ts) (fun ready _ => subject_needs ready a b ts) paid here

theorem empty_loop0 {T : Type} (rows : alloc.vec.Vec (alloc.vec.Vec T)) (ts : Slice T) (c : Usize)
    (none : ts.val = []) : heap.put_loop0 rows ts c 0#usize = ok rows := by
  unfold heap.put_loop0
  rw [loop]
  have last : ¬ (0#usize < ts.len) := by
    have : ts.len.val = 0 := by simp [none]
    scalar_tac
  simp only [heap.put_loop0.body,last,ite_false,bind_ok]

theorem empty_loop1 {T : Type} (rows : alloc.vec.Vec (alloc.vec.Vec T)) (ts : Slice T) (c : Usize)
    (none : ts.val = []) : heap.put_loop1 rows ts c 0#usize = ok rows := by
  unfold heap.put_loop1
  rw [loop]
  have last : ¬ (0#usize < ts.len) := by
    have : ts.len.val = 0 := by simp [none]
    scalar_tac
  simp only [heap.put_loop1.body,last,ite_false,bind_ok]

/-- A range of ids that a cell of the draft holds needs a free index in the same way. -/
theorem ids_needs (h : heap.Heap) (d : heap.Draft) (ts : Slice Usize)
    (place : ∀ r, h.place d = ok r → ∃ q, heap.put core.marker.CopyUsize h.ids ts
      (Array.to_slice (Std.Array.empty Usize)) = ok q) : Needs h d heap.Heap.ids ts.len := by
  intro fresh full r run
  unfold heap.Heap.insert_new at run
  obtain ⟨_,made,_⟩ := (bind_eq_ok ..).mp run
  obtain ⟨_,put⟩ := place _ made
  exact put_full _ (by simp) fresh full _ put

theorem list_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (ts : Slice Usize) :
    Sim m live prior (h.try_list host ts state)
      (Std.bind (h.intern (.List ts)) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  payload_ends (list_payload ts) (fun ready _ => ids_needs ready _ ts fun r run => by
    simp only [heap.Heap.place,lift_ok,bind_ok] at run
    obtain ⟨q,put,_⟩ := (bind_eq_ok ..).mp run
    exact ⟨q,put⟩) paid here

theorem match_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (owner : Usize) (ts : Slice Usize) :
    Sim m live prior (h.try_match host owner ts state)
      (Std.bind (h.intern (.Source owner (.Match ts))) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  payload_ends (match_payload owner ts) (fun ready _ => ids_needs ready _ ts fun r run => by
    simp only [heap.Heap.place,heap.Heap.put_req,lift_ok,bind_ok] at run
    obtain ⟨_,run,_⟩ := (bind_eq_ok ..).mp run
    obtain ⟨q,put,_⟩ := (bind_eq_ok ..).mp run
    exact ⟨q,put⟩) paid here

/-- The range of no source in an empty first chunk. -/
theorem no_source {rows : alloc.vec.Vec (alloc.vec.Vec Usize)} {ts : Slice Usize}
    (none : ts.val = []) (added : rows.val = [alloc.vec.Vec.new Usize]) :
    heap.put_sources rows ts =
      heap.put core.marker.CopyUsize rows ts (Array.to_slice (Std.Array.empty Usize)) := by
  have inside : ∀ {span : heap.Span}, SpanIn rows.val span →
      span.chunk.val = 0 ∧ span.start.val = 0 ∧ span.len.val = 0 := by
    rintro ⟨c,s,l⟩ ⟨w,at_,le⟩
    rw [added] at at_
    have c0 : c.val = 0 := by have := (List.getElem?_eq_some_iff.mp at_).1; simpa using this
    simp only [c0,List.getElem?_cons_zero,Option.some.injEq] at at_
    subst at_
    have : (alloc.vec.Vec.new Usize).val.length = 0 := rfl
    exact ⟨c0,by omega,by omega⟩
  have shared : SourceSuffix rows.val ts.val :=
    ⟨alloc.vec.Vec.new Usize,by simp [added],by simp [none],by simp [none]⟩
  obtain ⟨span,put,within,_⟩ := ((put_sources_cases rows ts).resolve_right fun h => h.1 shared).2
  have zero : span = ⟨0#usize,0#usize,0#usize⟩ := by
    obtain ⟨a,b,c⟩ := inside within
    obtain ⟨x,y,z⟩ := span
    simp only [heap.Span.mk.injEq]
    exact ⟨UScalar.eq_of_val_eq a,UScalar.eq_of_val_eq b,UScalar.eq_of_val_eq c⟩
  obtain ⟨fits,check,yes⟩ := spec_imp_exists (fits_tail_spec rows.deref 0#usize)
  rw [deref_val] at yes
  obtain rfl : fits = true := yes.mpr ⟨alloc.vec.Vec.new Usize,by simp [added],.inl rfl⟩
  have count : ts.len = 0#usize := UScalar.eq_of_val_eq (by simp [none])
  have other : (Array.to_slice (Std.Array.empty Usize)).len = 0#usize :=
    UScalar.eq_of_val_eq (by simp)
  have size : rows.len = 1#usize := UScalar.eq_of_val_eq (by simp [added])
  have sum : 0#usize + 0#usize = ok 0#usize := usize_add_eq_ok.mpr ⟨by simp,by simp⟩
  obtain ⟨i,sub,iv⟩ := usize_sub_ok (x := 1#usize) (y := 1#usize) (by simp)
  obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by rw [iv]; rfl)
  have read : rows.val[(0#usize : Usize).val]? = some (alloc.vec.Vec.new Usize) := by simp [added]
  rw [put,zero]
  unfold heap.put
  simp only [count,other,sum,bind_ok,check,ite_true,size,sub,vec_index_ok read,
    empty_loop0 rows ts _ none,empty_loop1 rows (Array.to_slice (Std.Array.empty Usize)) _ rfl]
  rfl

theorem violation_payload {original : alloc.vec.Vec (alloc.vec.Vec Usize)} {ts : Slice Usize}
    (missing : ¬ SourceSuffix original.val ts.val) :
    PayloadLaw Usize.Insts.Lemma_irEvalHeapPayload heap.Heap.ids (.Violation ts) ts.len original := by
  by_cases some : ts.val ≠ []
  · exact source_payload some missing
  have none : ts.val = [] := by simpa using some
  have empty : original.val = [] := by
    by_contra chunk
    have pos := List.length_pos_iff.mpr chunk
    exact missing ⟨_,List.getElem?_eq_getElem (by omega),by simp [none],by simp [none]⟩
  constructor
  · intros; rfl
  · intro M host h state r next prepared
    simp [Usize.Insts.Lemma_irEvalHeapPayload.prepare,prepared,uncurry]
  · intro h rows eq fresh room pushed
    subst original
    refine ⟨{h with ids := rows},by simp [
      Usize.Insts.Lemma_irEvalHeapPayload.publish,pushed],?_⟩
    have added := Lemma.Link.Replay.vec_push_ok_val pushed
    rw [empty,List.nil_append] at added
    have old := ((put_sources_cases h.ids ts).resolve_left (fun h => missing h.1)).2
    have put := fresh_same core.marker.CopyUsize (left := ts)
      (right := Array.to_slice (Std.Array.empty Usize)) (by simp) fresh room pushed
    have same : heap.Heap.place {h with ids := rows} (.Violation ts) =
        h.place (.Violation ts) := by
      simp only [heap.Heap.place,old,no_source none added,put]
    simp only [heap.Heap.insert_new,same]

theorem violation_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (ts : Slice Usize) :
    Sim m live prior (h.try_violation host ts state)
      (Std.bind (h.intern (.Violation ts)) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) := by
  obtain ⟨hit,call,post⟩ := spec_imp_exists (shared_sources_spec h.ids ts)
  unfold heap.Heap.try_violation
  simp only [call,bind_ok]
  cases hit with
  | some span => exact bare_ends paid here h _
  | none =>
    exact payload_ends (violation_payload post)
      (fun ready same => source_needs ready ts (by rwa [same])) paid here

/-- The checked copy of a type is the type. -/
theorem type_ends (paid : Passed m prior) (here : live state prior) (t : ir.syntax.Ty) :
    Sim m live prior (plan.types.try_ty (plan.premises.TableBuffer.Blanket Usize host)
        (plan.premises.TableBuffer.Blanket (Usize × I64) host)
        (plan.premises.TableBuffer.Blanket ir.syntax.KeyPart host) t state)
      (ok ((core.result.Result.Ok t : core.result.Result ir.syntax.Ty storage.Stop),())) := by
  have width : m.bits = Usize.numBits := Hosted.width host live
  obtain ⟨_,word⟩ := Grows.row (host := host) (m := m) (live := live) (T := Usize)
  obtain ⟨_,dimension⟩ := Grows.row (host := host) (m := m) (live := live) (T := Usize × I64)
  obtain ⟨_,key⟩ := Grows.row (host := host) (m := m) (live := live) (T := ir.syntax.KeyPart)
  intro d run
  cases ok_injective run
  obtain ⟨next,⟨call,alive,passed⟩ | ⟨reason,call,bytes,failure⟩⟩ :=
    CopyTrace.typeCopy (c := CopyTrace.checked m live) (state := state) (prior := prior)
      (s := ⟨_,_,_,0⟩) (CopyTrace.checked_fresh dimension.fresh width)
      (CopyTrace.checked_fresh word.fresh width) (CopyTrace.checked_fresh key.fresh width)
      ⟨here,paid⟩ t
  · exact ⟨_,call,_,.inl ⟨passed,rfl,alive⟩⟩
  · have stop : ∃ writes, GrowthStop m (prior ++ writes) reason := by
      rcases failure with ⟨rfl,stop⟩ | ⟨rfl,stop⟩ <;> exact ⟨_,_,stop⟩
    obtain ⟨writes,stop⟩ := stop
    refine ⟨_,call,writes,Or.inr ?_⟩
    simp only [Stopping.stop,or_false]
    exact ⟨reason,rfl,stop⟩

/-- The insertion of a requirement of a shape: the type takes the next slot. -/
theorem insert_shape (h : heap.Heap) (owner : Usize) (t : ir.syntax.Ty) :
    h.insert_new (.Source owner (.Shape t)) = (do
      let types ← h.types.push t
      let hash ← heap.hash_draft (.Source owner (.Shape t))
      heap.Heap.publish {h with types} (.Source owner (.Shape h.types.len)) hash) := by
  simp only [heap.Heap.insert_new,heap.Heap.place,heap.Heap.put_req,copy_ty_ok,bind_ok,
    Std.bind_assoc]
  by_cases room : h.types.val.length < Usize.max
  · obtain ⟨types,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec h.types t room)
    have size : types.len.val = h.types.val.length + 1 := by
      change types.val.length = _
      rw [contents]; simp
    obtain ⟨slot,minus,slotEq⟩ := usize_sub_ok (x := types.len) (y := 1#usize)
      (by rw [size]; simp)
    have eq : slot = h.types.len := by
      apply UScalar.eq_of_val_eq
      rw [slotEq,size,alloc.vec.Vec.len_val]
      simp
    simp only [push,minus,eq,bind_ok,uncurry]
  · have stuck : h.types.push t = .fail .maximumSizeExceeded := by
      unfold alloc.vec.Vec.push
      rw [dite_eq_right (by
        have : U32.max ≤ Usize.max := by
          rcases Usize.bounds_eq with h | h <;> rw [h]
          simp [U32.max,U64.max,U32.numBits,U64.numBits]
        simp only [Bool.or_eq_true,decide_eq_true_eq]
        omega)]
    rw [stuck]
    exact (Std.bind_fail _ _).trans (Std.bind_fail _ _).symm

theorem shape_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (owner : Usize) (t : ir.syntax.Ty) :
    Sim m live prior (h.try_shape host owner t state)
      (Std.bind (h.intern (.Source owner (.Shape t))) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) := by
  rw [intern_eq]
  unfold heap.Heap.try_shape
  refine Sim.assoc (Sim.pure fun o _ => ?_)
  cases o with
  | some id => simp only [bind_ok]; returned
  | none =>
  refine Sim.known (type_ends paid here t) (fun history a paid same => ?_)
    (by rintro G ⟨a,s⟩; stopped)
  obtain ⟨a,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,here⟩ := same
  simp only [uncurry,branch_ok,bind_ok]
  refine Sim.reserve_index here paid ?_ (fun history s paid here => ?_) (by refused)
  · intro full d run
    obtain ⟨r,run,_⟩ := (bind_eq_ok ..).mp run
    obtain ⟨ready,space,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨_,rfl⟩ := spaced_only space
    rw [insert_shape] at run
    obtain ⟨_,push,_⟩ := (bind_eq_ok ..).mp run
    exact push_full (by simpa using full) _ _ push
  simp only [uncurry,branch_ok,bind_ok]
  refine Sim.assoc ?_
  by_cases made : ∃ ready, spaced h = ok ready
  case neg =>
    intro d run
    obtain ⟨ready,space,_⟩ := (bind_eq_ok ..).mp run
    exact absurd ⟨ready,space⟩ made
  obtain ⟨ready,space⟩ := made
  have spaces := cell_space_ends (host := host) paid here h
  rw [space,bind_ok] at spaces
  rw [space,bind_ok]
  refine Sim.known spaces (fun history a paid same => ?_) (by rintro G ⟨a,h,s⟩; stopped)
  obtain ⟨a,ready,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,rfl,here⟩ := same
  obtain ⟨i,rfl⟩ := spaced_only space
  simp only [uncurry,branch_ok,bind_ok,insert_shape,Std.bind_assoc]
  refine Sim.pure fun types _ => Sim.pure fun hash _ => Sim.pure fun r _ => ?_
  returned

end Lemma.Simulation

simulated Lemma.eval.heap.Heap.try_bare by Lemma.Simulation.bare_ends
simulated Lemma.eval.heap.Heap.try_instance by Lemma.Simulation.instance_ends
simulated Lemma.eval.heap.Heap.try_subject by Lemma.Simulation.subject_ends
simulated Lemma.eval.heap.Heap.try_violation by Lemma.Simulation.violation_ends
simulated Lemma.eval.heap.Heap.try_list by Lemma.Simulation.list_ends
simulated Lemma.eval.heap.Heap.try_match by Lemma.Simulation.match_ends
simulated Lemma.eval.heap.Heap.try_shape by Lemma.Simulation.shape_ends

namespace Lemma.Simulation

open Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

theorem path_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (path : Usize) (part : heap.Seg) :
    Sim m live prior (h.try_path_push host path part state)
      (Std.bind (cells.path_push h path part) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  bare_ends paid here h _

theorem frame_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (id : Usize) (owner : Option Usize) :
    Sim m live prior (h.try_frame host id owner state)
      (Std.bind (cells.make_frame h id owner) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  bare_ends paid here h _

theorem value_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (id : Usize) :
    Sim m live prior (h.try_inst host id state)
      (Std.bind (cells.value_inst h id) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  bare_ends paid here h _

theorem ready_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (id : Usize) :
    Sim m live prior (h.try_ready host id state)
      (Std.bind (cells.thunk_ready h id) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  bare_ends paid here h _

theorem bool_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (value : Bool) :
    Sim m live prior (h.try_bool host value state)
      (Std.bind (cells.value_bool h value) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  bare_ends paid here h _

theorem pending_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (expr frame : Usize) :
    Sim m live prior (h.try_pending host expr frame state)
      (Std.bind (cells.thunk_pending h expr frame) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  bare_ends paid here h _

theorem nonempty_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (owner : Usize) :
    Sim m live prior (h.try_list_not_empty host owner state)
      (Std.bind (h.intern (.Source owner .ListNotEmpty)) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  bare_ends paid here h _

theorem present_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (owner : Usize) :
    Sim m live prior (h.try_present host owner state)
      (Std.bind (h.intern (.Source owner .Present)) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  bare_ends paid here h _

end Lemma.Simulation

simulated Lemma.eval.heap.Heap.try_path_push by Lemma.Simulation.path_ends
simulated Lemma.eval.heap.Heap.try_frame by Lemma.Simulation.frame_ends
simulated Lemma.eval.heap.Heap.try_inst by Lemma.Simulation.value_ends
simulated Lemma.eval.heap.Heap.try_ready by Lemma.Simulation.ready_ends

simulate Lemma.eval.cells.FrameBuffer.frame by simulate_method
simulate Lemma.eval.cells.RowBuffer.table_element by simulate_method
simulate Lemma.eval.steps.ApplicationBuffer.extend by simulate_method
simulate Lemma.eval.steps.ApplicationBuffer.value by simulate_method
simulate Lemma.eval.query.world.ProjectionBuffer.possible_row by simulate_method
simulated Lemma.eval.heap.Heap.try_bool by Lemma.Simulation.bool_ends
simulated Lemma.eval.heap.Heap.try_pending by Lemma.Simulation.pending_ends
simulated Lemma.eval.heap.Heap.try_list_not_empty by Lemma.Simulation.nonempty_ends
simulated Lemma.eval.heap.Heap.try_present by Lemma.Simulation.present_ends
simulate Lemma.eval.cells.OperandBuffer.boolean by simulate_method
simulate Lemma.eval.steps.ListBuffer.ready by simulate_method
simulate Lemma.eval.steps.ListBuffer.list by simulate_method
simulate Lemma.eval.steps.ListBuffer.pending by simulate_method
