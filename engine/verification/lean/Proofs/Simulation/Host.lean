module
public import Proofs.Simulation.Core
public import Proofs.Query.HostSpaceMeasure
public import Proofs.Query.HostSpaceTable
public import Proofs.Steps.Replay

/-! The host of a simulation: every vector that the query and the mandatory analysis grow follows
the host contract, with some element size. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir.Execution Lemma.Link.PlanRoom Lemma.Proofs
open Lemma.Link Lemma

namespace Lemma.Simulation

variable {M : Type}

/-- The host answers for the vectors of `T`. -/
class Grows (host : eval.storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (T : Type) : Prop where
  row : ∃ stride, QueryVector T host m live stride

/-- The host answers for every vector of the query and of the mandatory analysis. -/
class Hosted (host : eval.storage.Storage M) (m : Machine) (live : M → List Event → Prop) :
    Prop where
  width : m.bits = Usize.numBits
  machine : Nonempty (DependencyMachine host m live)
  bool : Grows host m live Bool
  limb : Grows host m live U32
  word : Grows host m live Usize
  index : Grows host m live (Option Usize)
  pair : Grows host m live (Usize × Usize)
  exponent : Grows host m live I64
  dimension : Grows host m live (Usize × I64)
  wide : Grows host m live (Usize × I128)
  triple : Grows host m live (Usize × Usize × Usize)
  term : Grows host m live (Usize × plan.measures.Wide)
  terms : Grows host m live (alloc.vec.Vec (Usize × plan.measures.Wide))
  words : Grows host m live (alloc.vec.Vec Usize)
  limbs : Grows host m live (alloc.vec.Vec U32)
  dimensions : Grows host m live (alloc.vec.Vec (Usize × I64))
  key : Grows host m live ir.syntax.KeyPart
  type : Grows host m live ir.syntax.Ty
  rational : Grows host m live math.rationals.Rational
  cell : Grows host m live eval.heap.Cell
  step : Grows host m live (Usize × Usize × eval.heap.Seg)
  fact : Grows host m live eval.paths.PathFacts
  entry : Grows host m live eval.table.KeyEntry
  argument : Grows host m live eval.heap.Arg
  arguments : Grows host m live (alloc.vec.Vec eval.heap.Arg)
  enclosing : Grows host m live eval.heap.Enclosing
  enclosings : Grows host m live (alloc.vec.Vec eval.heap.Enclosing)
  row : Grows host m live eval.heap.Row
  rows : Grows host m live (alloc.vec.Vec eval.heap.Row)
  registry : Grows host m live eval.keyed.KeyedIndex
  item : Grows host m live eval.steps_lists.Item
  known : Grows host m live eval.given.KnownPath
  found : Grows host m live eval.paths.Found
  outcome : Grows host m live eval.outcome.Outcome
  place : Grows host m live eval.outcome.Place
  places : Grows host m live (alloc.vec.Vec eval.outcome.Place)
  asked : Grows host m live (Usize × Option eval.outcome.Place)
  memo : Grows host m live eval.outcome.Entry
  record : Grows host m live eval.query.table.Record
  rep : Grows host m live eval.query.table.Rep
  set : Grows host m live eval.query.table.IdSet
  candidate : Grows host m live (Option (eval.query.table.Rep × Option eval.outcome.Place))
  given : Grows host m live eval.query.machine.GivenAt
  keys : Grows host m live eval.query.machine.KeySet
  reached : Grows host m live eval.query.world.Reached
  walk : Grows host m live eval.query.world.Walk
  way : Grows host m live eval.query.ways.Way
  link : Grows host m live (Option eval.query.ways.Link)
  edge : Grows host m live (Usize × Usize × eval.query.table.IdSet)
  pattern : Grows host m live eval.query.graph.SegPat
  out : Grows host m live (Usize × eval.query.graph.SegPat × Usize)
  site : Grows host m live (eval.heap.Seg × Usize)
  sites : Grows host m live (alloc.vec.Vec (eval.heap.Seg × Usize))
  integer : Grows host m live eval.query.hnf.Integer
  integers : Grows host m live (alloc.vec.Vec eval.query.hnf.Integer)
  pivot : Grows host m live eval.query.hnf.Pivot

attribute [instance] Hosted.bool Hosted.limb Hosted.word Hosted.index Hosted.pair Hosted.exponent
  Hosted.dimension Hosted.wide Hosted.triple Hosted.term Hosted.terms Hosted.words Hosted.limbs
  Hosted.dimensions Hosted.key Hosted.type Hosted.rational Hosted.cell Hosted.step Hosted.fact
  Hosted.entry Hosted.argument Hosted.arguments Hosted.enclosing Hosted.enclosings Hosted.row
  Hosted.rows Hosted.registry Hosted.item Hosted.known Hosted.found Hosted.outcome Hosted.place
  Hosted.places Hosted.asked Hosted.memo Hosted.record Hosted.rep Hosted.set Hosted.candidate
  Hosted.given Hosted.keys Hosted.reached Hosted.walk Hosted.way Hosted.link Hosted.edge
  Hosted.pattern Hosted.out Hosted.site Hosted.sites Hosted.integer Hosted.integers Hosted.pivot

variable {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {T : Type}

/-- A reservation returns the vector as it was: granted at a live state, or stopped at the request
that the machine does not pass. -/
theorem vector_reserve_ends {stride : Usize} (row : QueryVector T host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior)
    (paid : Passed m prior) (cells : alloc.vec.Vec T) (count : Usize) :
    ∃ out next writes, eval.storage.reserve host state cells count = ok (out,next,cells) ∧
      ((out = .Ok () ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
        ∃ reason, out = .Err reason ∧ GrowthStop m (prior ++ writes) reason) := by
  obtain ⟨n,_,_,at_⟩ := row.observe here cells
  obtain ⟨cap,eq,layout⟩ := (at_ (count.val - 1)).observed
  by_cases fits : count.val * stride.val < 2 ^ (m.bits - 1)
  · obtain ⟨⟨out,next,v⟩,call,same,result⟩ := spec_imp_exists
      (reserve_live cells count cap layout (fun less => by
        obtain ⟨next,call,resume⟩ := (at_ (count.val - 1)).grow count (by scalar_tac)
          (by scalar_tac) fits
        exact ⟨next,call,resume⟩) here paid width fits)
    dsimp only at same result
    subst same
    refine ⟨out,next,requested count.val stride (decide (cap < count)),call,?_⟩
    cases out with
    | Ok u => exact .inl ⟨rfl,result.1,result.2.1⟩
    | Err reason =>
      obtain ⟨rfl,failed⟩ := result
      exact .inr ⟨_,rfl,_,by simpa using failed []⟩
  · by_cases less : cap < count
    · obtain ⟨⟨out,next,v⟩,call,same,_,res⟩ := spec_imp_exists
        (reserve_spec host state cells count cap stride (prior := prior) width
          layout (fun _ fit => (fits fit).elim))
      dsimp only at same res
      subst same
      have result := reservation_spec paid width res
      simp only [requested,decide_eq_true less,ite_true] at result
      refine ⟨out,next,[.allocate (count.val * stride.val)],call,.inr ?_⟩
      have fail : ResourceFailureAt m (prior ++ [.allocate (count.val * stride.val)])
          (.layout (count.val * stride.val)) :=
        ⟨prior,_,[],rfl,by simp [Event.check,fits],paid⟩
      cases out with
      | Ok =>
        have fit := passed_iff.mp result
        exact (no_failure fit.1 fit.2 _ fail).elim
      | Err reason =>
        have failed := by simpa using result []
        have eq := ResourceFailureAt.unique (failed :
          ResourceFailureAt m (prior ++ [.allocate (count.val * stride.val)])
            (stopAt count.val stride reason)) fail
        refine ⟨reason,rfl,?_⟩
        cases reason with
        | Layout => exact ⟨_,failed⟩
        | Refused => cases eq
        | Index => cases eq
    · refine ⟨.Ok (),state,[],?_,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
      unfold eval.storage.reserve eval.storage.reserve_for
      simp only [layout,bind_ok,uncurry,show count ≤ cap by scalar_tac,ite_true]

theorem reserve_ends [Hosted host m live] [Grows host m live T] (here : live state prior)
    (paid : Passed m prior) (cells : alloc.vec.Vec T) (count : Usize) :
    ∃ out next writes, eval.storage.reserve host state cells count = ok (out,next,cells) ∧
      ((out = .Ok () ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
        ∃ reason, out = .Err reason ∧ GrowthStop m (prior ++ writes) reason) := by
  obtain ⟨_,row⟩ := Grows.row (host := host) (m := m) (live := live) (T := T)
  exact vector_reserve_ends row (Hosted.width host live) here paid cells count

/-- A reservation, which the direct run does not make, before the rest of the call. -/
theorem Sim.reserve {γ δ : Type} [Paired M γ δ] [Stopping γ] [Hosted host m live]
    [Grows host m live T] (here : live state prior) (paid : Passed m prior)
    {cells : alloc.vec.Vec T} {count : Usize}
    {k : core.result.Result Unit eval.storage.Stop × M × alloc.vec.Vec T → Result γ}
    {y : Result δ}
    (next : ∀ (history : List Event) s, Passed m history → live s history →
      Sim m live history (k (.Ok (),s,cells)) y)
    (stops : ∀ (G : eval.storage.Stop → Prop) reason s, G reason →
      ∃ c, k (.Err reason,s,cells) = .ok c ∧ Stopping.stop G c) :
    Sim m live prior (Std.bind (eval.storage.reserve host state cells count) k) y := by
  intro d run
  obtain ⟨out,s,writes,call,⟨rfl,alive,passed⟩ | ⟨reason,rfl,stop⟩⟩ :=
    reserve_ends (host := host) here paid cells count
  · obtain ⟨c,rest,ended⟩ := next _ s passed alive d run
    exact ⟨c,by rw [call,bind_ok]; exact rest,ended.extend⟩
  · obtain ⟨c,rest,kept⟩ := stops _ reason s stop
    exact ⟨c,by rw [call,bind_ok]; exact rest,writes,.inr kept⟩

/-- A reservation for one more element. The direct run does not return when no index is left. -/
theorem Sim.reserve_index {γ δ : Type} [Paired M γ δ] [Stopping γ] [Hosted host m live]
    [Grows host m live T] (here : live state prior) (paid : Passed m prior)
    {cells : alloc.vec.Vec T} {index : Usize}
    {k : core.result.Result Unit eval.storage.Stop × M × alloc.vec.Vec T → Result γ}
    {y : Result δ} (full : index.val = Usize.max → ∀ d, y ≠ ok d)
    (next : ∀ (history : List Event) s, Passed m history → live s history →
      Sim m live history (k (.Ok (),s,cells)) y)
    (stops : ∀ (G : eval.storage.Stop → Prop) reason s, G reason →
      ∃ c, k (.Err reason,s,cells) = .ok c ∧ Stopping.stop G c) :
    Sim m live prior (Std.bind (eval.storage.reserve_index host state cells index) k) y := by
  by_cases last : index.val = Usize.max
  · intro d run
    exact absurd run (full last d)
  obtain ⟨count,add,_⟩ : ∃ count, index.checked_add 1#usize = some count ∧ True := by
    have h := Usize.checked_add_bv_spec index 1#usize
    cases eq : index.checked_add 1#usize with
    | none => rw [eq] at h; scalar_tac
    | some c => exact ⟨c,rfl,trivial⟩
  have same : eval.storage.reserve_index host state cells index =
      eval.storage.reserve host state cells count := by
    simp only [eval.storage.reserve_index,eval.storage.reserve_index_for,eval.storage.reserve,
      lift,add]
    exact bind_ok _ _
  rw [same]
  exact Sim.reserve here paid next stops

theorem Sim.ite {γ δ : Type} [Paired M γ δ] [Stopping γ] {c : Prop} [Decidable c]
    {x x' : Result γ} {y y' : Result δ} (yes : c → Sim m live prior x y)
    (no : ¬ c → Sim m live prior x' y') :
    Sim m live prior (if c then x else x') (if c then y else y') := by
  by_cases h : c
  · simpa only [h,ite_true] using yes h
  · simpa only [h,ite_false] using no h

/-- The same choice, which the direct run makes for a value and the checked run for the rest. -/
theorem Sim.ite_bind {γ δ ε : Type} [Paired M γ δ] [Stopping γ] {c : Prop} [Decidable c]
    {x x' : Result γ} {y y' : Result ε} {k : ε → Result δ}
    (yes : c → Sim m live prior x (Std.bind y k))
    (no : ¬ c → Sim m live prior x' (Std.bind y' k)) :
    Sim m live prior (if c then x else x') (Std.bind (if c then y else y') k) := by
  by_cases h : c
  · simpa only [h,ite_true] using yes h
  · simpa only [h,ite_false] using no h

theorem branch_err {α E : Type} (reason : E) :
    core.result.Result.Insts.CoreOpsTry.branch
      (.Err reason : core.result.Result α E) = ok (.Break (.Err reason)) := rfl

theorem branch_ok {α E : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch
      (.Ok value : core.result.Result α E) = ok (.Continue value) := rfl

theorem from_residual (α : Type) {E : Type} (reason : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame E) (.Err reason) = ok (.Err reason) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem allocated_err {α : Type} (reason : eval.storage.Stop) :
    eval.query.astep.lists.allocated (T := α) (.Err reason) = ok (.Err (.Stop reason)) := rfl

/-- Closes the end of a run: the values are equal and the host is live. -/
macro "returned" : tactic => `(tactic| (
  refine Sim.ret (by assumption) ?_
  first
    | rfl
    | (simp only [Paired.rel,true_and,and_true]; done)
    | (simp only [Paired.rel,true_and,and_true]; assumption)))

/-- Decides on an answer of the host that is known. -/
macro "decided" : tactic => `(tactic| simp only [branch_ok,branch_err,from_residual,bind_ok])

/-- Uses a value that is known. -/
macro "settled" : tactic => `(tactic| simp only [bind_ok])

/-- Uses the equalities between the parts of two values. -/
macro "obtain_same " h:ident : tactic => `(tactic| (
  repeat
    first
      | (obtain ⟨eq,$h⟩ := $h
         first
           | subst eq
           | skip)
  try subst $h))

theorem next_index {i n : Std.Usize} (below : i < n) : ∃ j, i + 1#usize = ok j := by
  obtain ⟨j,run,_⟩ := Lemma.Proofs.spec_imp_exists
    (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨j,run⟩

/-- After a stop the rest of a call returns the stop. -/
macro "stopped" : tactic => `(tactic| (
  intro stop
  first
    | (simp only [Stopping.stop,or_false,false_or,false_and,exists_const,exists_false] at stop; done)
    | (simp only [Stopping.stop,or_false,false_or,false_and,exists_const,exists_false] at stop
       obtain ⟨reason,eq,holds⟩ := stop
       subst eq
       simp only [uncurry,Carries.carry,id,branch_err,bind_ok,from_residual,allocated_err]
       try (obtain ⟨_,next⟩ := next_index (by assumption); simp only [next,bind_ok])
       refine ⟨_,Eq.refl _,?_⟩
       simp only [Stopping.stop,or_false,false_or]
       first | exact ⟨_,Eq.refl _,holds⟩ | exact ⟨_,Eq.refl _,_,Eq.refl _,holds⟩)))

/-- After a refused reservation the rest of the call returns the stop. -/
macro "refused" : tactic => `(tactic| (
  intro G reason s holds
  simp only [uncurry,branch_err,bind_ok,from_residual,allocated_err]
  refine ⟨_,Eq.refl _,?_⟩
  simp only [Stopping.stop,or_false,false_or]
  exact ⟨_,Eq.refl _,holds⟩))

/-- A push on a vector without a free index does not return. -/
theorem push_full {v : alloc.vec.Vec T} (full : v.val.length = Usize.max) (x : T)
    (d : alloc.vec.Vec T) : v.push x ≠ ok d := by
  intro run
  have eq := congrArg List.length (Lemma.Link.Replay.vec_push_ok_val run)
  have := d.property
  rw [List.length_append,List.length_singleton,full] at eq
  omega

theorem next_full {i : Usize} (full : i.val = Usize.max) (j : Usize) : i + 1#usize ≠ ok j := by
  intro run
  have h := UScalar.add_equiv i 1#usize
  rw [run] at h
  have := j.hBounds
  simp only [Result.match.ok] at h
  scalar_tac

/-- The direct run does not return when no index is left: its first step uses the next index. -/
macro "full" : tactic => `(tactic| (
  intro full d run
  first
    | (obtain ⟨_,start,_⟩ := (Lemma.Link.HeapSpec.bind_eq_ok ..).mp run
       first
         | exact push_full (by simpa using full) _ _ start
         | exact next_full (by simpa using full) _ start)
    | exact push_full (by simpa using full) _ _ run
    | exact next_full (by simpa using full) _ run))

/-- A round that starts with a kept stop gives the stop. -/
macro "kept" : tactic => `(tactic| (
  intro stop
  first
    | (simp only [Stopping.stop,or_false,false_or,false_and,exists_const,exists_false] at stop; done)
    | (simp only [Stopping.stop,or_false,false_or,false_and,exists_const,exists_false] at stop
       obtain ⟨reason,eq,holds⟩ := stop
       subst eq
       first
         | (refine ⟨_,Eq.refl _,?_⟩
            simp only [Stopping.stop,or_false,false_or]
            exact ⟨_,Eq.refl _,holds⟩)
         | (simp only [eval.paths.Paths.read_path_loop0.body,eval.paths.Paths.read_path_loop1.body,
              Carries.carry,id,bind_ok,Bool.false_eq_true,ite_false]
            split <;> refine ⟨_,Eq.refl _,?_⟩ <;>
              simp only [Stopping.stop,or_false,false_or] <;> exact ⟨_,Eq.refl _,holds⟩))))

end Lemma.Simulation
