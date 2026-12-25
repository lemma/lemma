module
public import Proofs.Query.ConditionFastStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.machine QueryContract RequiredLoop

variable {ctx : eval.context.Ctx} {h : heap.Heap} {ms : Requireds} {W : query.world.World}
  {ps : List Place} {c : Ctx} {d : Region c} {y : Place} {i : Nat} {choice : Bool}

def Visited (ps : List Place) (ms : Requireds) (i : Nat) (y : Place) :=
  ∃ j < i, ∃ id : Usize, ms.made.val[j]? = some id ∧ ps[id.val]? = some y

structure FastPrefix (ps : List Place) (ms : Requireds) (i : Nat) (choice : Bool) : Prop where
  plain : ∀ {y}, Visited ps ms i y → probe y.expr = false
  first : ∀ {y}, Visited ps ms i y → singleChoice y.expr = true → choice = true
  unique : ∀ {x y}, Visited ps ms i x → singleChoice x.expr = true →
    Visited ps ms i y → singleChoice y.expr = true → x = y

theorem FastPrefix.add {id : Usize} {next : Bool} (before : FastPrefix ps ms i choice)
    (read : ms.made.val[i]? = some id) (loc : ps[id.val]? = some y)
    (step : FlagStep y.expr choice next false) : FastPrefix ps ms (i+1) next := by
  obtain ⟨plain,keep,first⟩ := step rfl
  have previous : ∀ {x}, Visited ps ms (i+1) x → Visited ps ms i x ∨ x = y := by
    rintro x ⟨j,lt,q,get,pos⟩
    by_cases same : j = i
    · subst j
      cases Option.some.inj (read.symm.trans get)
      exact .inr (Option.some.inj (pos.symm.trans loc))
    exact .inl ⟨j,by omega,q,get,pos⟩
  have clash : ∀ {x}, Visited ps ms i x → singleChoice x.expr = true →
      singleChoice y.expr = true → False := by
    intro x visited one second
    have := before.first visited one
    rw [(first second).1] at this
    contradiction
  constructor
  · intro x seen
    rcases previous seen with old | rfl
    · exact before.plain old
    · exact plain
  · intro x seen one
    rcases previous seen with old | rfl
    · exact keep (before.first old one)
    · exact (first one).2
  · intro x z sx hx sz hz
    rcases previous sx with px | rfl <;> rcases previous sz with pz | rfl
    · exact before.unique px hx pz hz
    · exact (clash px hx hz).elim
    · exact (clash pz hz hx).elim
    · rfl

theorem FastPrefix.done {nodes : List ir.program.Node}
    (seen : FastPrefix ps ms ms.made.val.length choice) (all : Made ms)
    (rows : SolvedRows d nodes W h ms ps) : Unsplit d := by
  have complete : ∀ {y}, d.active y → Visited ps ms ms.made.val.length y := by
    intro y active
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp (rows.present active)
    obtain ⟨id,mem,eq⟩ := all.all i ((rows.finished get).mp active)
    obtain ⟨j,atIndex⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨j,(List.getElem?_eq_some_iff.mp atIndex).1,id,atIndex,by rwa [eq]⟩
  exact ⟨fun active => seen.plain (complete active),
    fun hx x hy y => seen.unique (complete hx) x (complete hy) y⟩

theorem SolvedRows.fast_loop {i : Usize} {choice split : Bool}
    (rows : SolvedRows d ctx.program.exprs.nodes.val W h ms ps) (all : Made ms)
    (size : ms.sets.val.length ≤ ps.length)
    (prefixOk : split = false → FastPrefix ps ms i.val choice) :
    can_split_loop ctx.program ctx.annotations ctx.tables ctx.request W.table.places.slice
      ms.made.slice choice split i ⦃ r => r = false → Unsplit d ⦄ := by
  unfold can_split_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < Slice.len ms.made.slice
  case neg =>
    simp only [can_split_loop.body,lt,↓reduceIte,bind_ok,spec_ok]
    intro off
    have last : ms.made.val.length ≤ i.val := le_of_not_gt (fun h => lt ((slice_len_lt _ _).mpr h))
    have weaken : ∀ {x}, Visited ps ms ms.made.val.length x → Visited ps ms i.val x := by
      rintro x ⟨j,prior,read⟩
      exact ⟨j,lt_of_lt_of_le prior last,read⟩
    have old := prefixOk off
    exact FastPrefix.done (choice := choice) ⟨fun h => old.plain (weaken h),
      fun h => old.first (weaken h),fun hx x hy => old.unique (weaken hx) x (weaken hy)⟩ all rows
  cases split
  case true => simp only [can_split_loop.body,lt,↓reduceIte,bind_ok,spec_ok,Bool.true_eq_false,false_implies]
  have index : i.val < ms.made.val.length := (slice_len_lt _ _).mp lt
  have read := List.getElem?_eq_getElem index
  have slot := (all.lt _ (List.mem_of_getElem? read)).trans_le size
  have loc := List.getElem?_eq_getElem slot
  obtain ⟨p,get,rep⟩ := Lemma.Link.forall₂_getElem?' rows.table.1 loc
  obtain ⟨j,inc,eq⟩ := ga_add_one i (by have := ms.made.property; omega)
  obtain ⟨next,stop,call,step⟩ := fast_step (ctx := ctx) (made := ms.made.slice)
    (ps := W.table.places.slice) (i := i) read get rep inc choice
  simp only [call,bind_ok]
  refine rows.fast_loop (i := j) (choice := next) (split := stop) all size ?_
  intro off
  rw [eq]
  subst stop
  exact (prefixOk rfl).add read loc step
termination_by ms.made.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution.Conditions

namespace Lemma.Link.RequiredLoop

open Lemma.Ir Lemma.Ir.Execution.Conditions Lemma.eval

theorem Solution.can_split_spec {origin : SolveStart} {ctx : eval.context.Ctx}
    {c : Ctx} {depth : Nat} {π : Place} {W : query.world.World} {h : heap.Heap}
    {ms : query.machine.Requireds} {id : Usize} {es : List Entry}
    (sol : Solution origin true ctx.program.exprs.nodes.val c (some depth) π W h (ms,id))
    (setup : Setup c c.ann) (law : TotalLaw c es) (entry : HasEntry es π) :
    query.machine.can_split ctx W.table.places.slice ms.made.slice
      ⦃ r => r = false → ∀ k, RequiredByForm c c.ann π k ↔ RefinedRequired c c.ann π Set.univ k ⦄ := by
  obtain ⟨d,active,ps,_,rows⟩ := solution_region sol
  obtain ⟨_,_,_,_,last,_,_⟩ := sol
  have size := last.rnd.st.requireds.le
  rw [← last.rnd.st.world.table.1.length_eq,rows.table.1.length_eq] at size
  have empty : FastPrefix ps ms (0#usize).val false := by
    constructor <;> simp [Visited]
  refine spec_mono (rows.fast_loop (ctx := ctx) (i := 0#usize) (split := false)
    (choice := false) last.rnd.made size (fun _ => empty)) ?_
  exact fun _ checked off => (checked off).required setup law active entry

end Lemma.Link.RequiredLoop
