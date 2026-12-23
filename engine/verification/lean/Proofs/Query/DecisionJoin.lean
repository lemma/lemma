module
public import Proofs.Query.DecisionCopy
public import Proofs.Query.RustRecord

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable Lemma.eval.query.table

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}

abbrev MergeCall (S α : Type) := S → Result (core.result.Result α storage.Stop × S)

/-- Checked set construction either reproduces the direct result and continues
from the extended history, or records the first failed growth. -/
def MergeRun {α : Type} (m : Machine) (live : M → List Event → Prop) (bound : Nat)
    (checked : MergeCall M α) (direct : MergeCall Unit α) : Prop :=
  ∀ ⦃state prior⦄, live state prior → Passed m prior →
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ dst, checked state = ok (.Ok dst,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes) ∧ direct () = ok (.Ok dst,())) ∨
      ∃ reason, checked state = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason

def thenMerge {S α β : Type} (step : MergeCall S α)
    (rest : α → MergeCall S β) : MergeCall S β := fun state => do
  let (r,next) ← step state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue val => rest val next
  | .Break residual =>
    let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      β (core.convert.FromSame storage.Stop) residual
    ok (r',next)

theorem MergeRun.chain {α β : Type} {a : MergeCall M α} {d : MergeCall Unit α}
    {f : α → MergeCall M β} {g : α → MergeCall Unit β}
    (first : MergeRun m live bound a d) (rest : ∀ x, MergeRun m live bound (f x) (g x)) :
    MergeRun m live bound (thenMerge a f) (thenMerge d g) := by
  intro state prior here paid
  obtain ⟨xs,cx,s,⟨x,ca,sa,pa,da⟩ | ⟨reason,ca,stop⟩⟩ := first here paid
  · obtain ⟨ys,cy,t,r⟩ := rest x sa pa
    refine ⟨_,.append cx cy,t,?_⟩
    simp only [thenMerge,ca,da,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      ← List.append_assoc]
    exact r
  · refine ⟨_,cx,s,.inr ⟨reason,?_,stop⟩⟩
    simp [thenMerge,ca,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem MergeRun.pure {α : Type} (x : α) :
    MergeRun m live bound (fun s => ok (.Ok x,s)) (fun s => ok (.Ok x,s)) := by
  intro state prior here paid
  exact ⟨[],.empty,state,.inl ⟨x,rfl,by simpa using here,by simpa using paid,rfl⟩⟩

theorem MergeHost.start_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) :
    MergeRun m live bound (IdSet.try_new (table.IndexBuffer.Blanket host))
      (IdSet.try_new directIds) := by
  intro state prior here paid
  obtain ⟨s,res⟩ := b.empty_decision width here paid
  refine ⟨_,.start b.wordSize,s,?_⟩
  rcases res with ⟨a,ca,sa,pa,da⟩ | stop
  · exact .inl ⟨a,ca,sa,pa,by simp only [direct_new_ids,da,bind_ok]⟩
  · exact .inr stop

theorem MergeHost.union_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) {x y : IdSet} {xs ys : List Nat}
    (left : IdSetRep x xs) (right : IdSetRep y ys) (count : xs.length + ys.length ≤ bound)
    (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (IdSet.try_union (table.IndexBuffer.Blanket host) x y)
      (IdSet.try_union directIds x y) := by
  intro state prior here paid
  obtain ⟨xs,cx,s,res⟩ := b.decision_union width here paid left right count room
  refine ⟨_,cx,s,?_⟩
  rcases res with ⟨a,ca,sa,pa,da,-⟩ | stop
  · exact .inl ⟨a,ca,sa,pa,direct_copy_result (call := IdSet.try_union directIds x y ()) da⟩
  · exact .inr stop

private def collectParts {S : Type} (ls insts other : MergeCall S IdSet) : MergeCall S Parts :=
  thenMerge ls fun a => thenMerge insts fun b => thenMerge other fun c =>
    fun s => ok (.Ok ⟨a,b,c⟩,s)

private theorem MergeRun.collect {x y z : MergeCall M IdSet} {a b c : MergeCall Unit IdSet}
    (l : MergeRun m live bound x a) (i : MergeRun m live bound y b)
    (o : MergeRun m live bound z c) :
    MergeRun m live bound (collectParts x y z) (collectParts a b c) := by
  unfold collectParts
  apply MergeRun.chain l
  intro u
  apply MergeRun.chain i
  intro v
  apply MergeRun.chain o
  intro w
  exact MergeRun.pure _

theorem MergeRun.transfer {α : Type} {a c : MergeCall M α} {d e : MergeCall Unit α}
    (run : MergeRun m live bound a d) (left : ∀ s, c s = a s) (right : ∀ s, e s = d s) :
    MergeRun m live bound c e := by
  rwa [funext left,funext right]

local macro "merge_calls" : tactic =>
  `(tactic| (intro s
             simp only [Parts.join,Parts.try_empty,Parts.at_top,Rep.try_join,collectParts,thenMerge,
               Bool.false_eq_true,↓reduceIte,bind_ok]
             repeat' (congr 1; funext ⟨r,t⟩; cases r <;>
               simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok])))

variable {nodes : List ir.program.Node} {h : heap.Heap}

theorem MergeHost.join_parts (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) {p q : Parts} {P Q : AParts}
    (hp : PartsRep nodes h p P) (hq : PartsRep nodes h q Q)
    (count : P.size + Q.size ≤ bound) (room : bound + 2 ≤ Usize.max) (top : Bool) :
    MergeRun m live bound (Parts.join (table.IndexBuffer.Blanket host) p q top)
      (Parts.join directIds p q top) := by
  obtain ⟨⟨ls,hl,fl⟩,⟨ins,hi,fi⟩,⟨os,ho,fo⟩⟩ := hp
  obtain ⟨⟨ls',hl',fl'⟩,⟨ins',hi',fi'⟩,⟨os',ho',fo'⟩⟩ := hq
  have l := fl.length_eq
  have i := fi.length_eq
  have o := fo.length_eq
  have l' := fl'.length_eq
  have i' := fi'.length_eq
  have o' := fo'.length_eq
  unfold AParts.size at count
  have a := b.union_run width hi hi' (by omega) room
  have c := b.union_run width ho ho' (by omega) room
  cases top
  · exact ((b.union_run width hl hl' (by omega) room).collect a c).transfer (by merge_calls) (by merge_calls)
  · exact ((b.start_run width).collect a c).transfer (by merge_calls) (by merge_calls)

theorem MergeHost.at_top (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) {p : Parts} {P : AParts}
    (hp : PartsRep nodes h p P) (count : P.size ≤ bound) (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (Parts.at_top (table.IndexBuffer.Blanket host) p)
      (Parts.at_top directIds p) := by
  obtain ⟨-,i,o⟩ := represented_parts_lengths hp count
  have copy (s : IdSet) (size : s.items.val.length ≤ bound) :
      MergeRun m live bound (IdSet.try_copy (table.IndexBuffer.Blanket host) s)
        (IdSet.try_copy directIds s) :=
    fun ⦃_ _⦄ here paid => b.decision_copy width here paid s size room
  exact ((b.start_run width).collect (copy _ i) (copy _ o)).transfer (by merge_calls) (by merge_calls)

theorem MergeHost.start_parts (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) :
    MergeRun m live bound (Parts.try_empty (table.IndexBuffer.Blanket host))
      (Parts.try_empty directIds) :=
  by
    exact ((b.start_run width).collect (b.start_run width) (b.start_run width)).transfer (by merge_calls) (by merge_calls)

theorem MergeRun.wrap {a : MergeCall M Parts} {d : MergeCall Unit Parts}
    (run : MergeRun m live bound a d) (f : Parts → Rep) :
    MergeRun m live bound (thenMerge a (fun x s => ok (.Ok (f x),s)))
      (thenMerge d (fun x s => ok (.Ok (f x),s))) :=
  run.chain fun x => MergeRun.pure (f x)

/-- Every branch of a join uses the inherited history. A top result
retains instances and other values without first materializing the lists. -/
theorem MergeHost.join_reps (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) {x y : Rep} {X Y : ARep}
    (hx : RepRep nodes h x X) (hy : RepRep nodes h y Y)
    (count : X.size + Y.size ≤ bound) (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (Rep.try_join (table.IndexBuffer.Blanket host) x y)
      (Rep.try_join directIds x y) := by
  simp only [ARep.size] at count
  cases x with
  | Top p =>
    obtain ⟨P,rfl,hp⟩ := repRep_top hx
    cases y with
    | Top q =>
      obtain ⟨Q,rfl,hq⟩ := repRep_top hy
      exact ((b.join_parts width hp hq count room true).wrap Rep.Top).transfer (by merge_calls) (by merge_calls)
    | Plain g q =>
      obtain ⟨Q,rfl,hq⟩ := repRep_plain hy
      exact ((b.join_parts width hp hq count room true).wrap Rep.Top).transfer (by merge_calls) (by merge_calls)
    | Single j =>
      exact ((b.at_top width hp (Nat.le_trans (Nat.le_add_right ..) count) room).wrap Rep.Top).transfer (by merge_calls) (by merge_calls)
  | Single i =>
    cases y with
    | Top q =>
      obtain ⟨Q,rfl,hq⟩ := repRep_top hy
      exact ((b.at_top width hq (Nat.le_trans (Nat.le_add_left ..) count) room).wrap Rep.Top).transfer (by merge_calls) (by merge_calls)
    | Single j =>
      unfold Rep.try_join
      simp only
      by_cases eq : i = j <;> simp only [eq,↓reduceIte]
      · exact MergeRun.pure _
      · exact ((b.start_parts width).wrap Rep.Top).transfer (by merge_calls) (by merge_calls)
    | Plain g q =>
      obtain ⟨Q,rfl,hq⟩ := repRep_plain hy
      have top := (b.at_top width hq (Nat.le_trans (Nat.le_add_left ..) count) room).wrap Rep.Top
      obtain ⟨v,call,-⟩ := spec_imp_exists (parts_is_empty_spec hq)
      unfold Rep.try_join
      simp only
      cases g <;> cases v <;> simp only [call,bind_ok,Bool.false_eq_true,↓reduceIte]
      all_goals first | exact MergeRun.pure _ | exact top.transfer (by merge_calls) (by merge_calls)
  | Plain f p =>
    obtain ⟨P,rfl,hp⟩ := repRep_plain hx
    cases y with
    | Top q =>
      obtain ⟨Q,rfl,hq⟩ := repRep_top hy
      exact ((b.join_parts width hp hq count room true).wrap Rep.Top).transfer (by merge_calls) (by merge_calls)
    | Single j =>
      have top := (b.at_top width hp (Nat.le_trans (Nat.le_add_right ..) count) room).wrap Rep.Top
      obtain ⟨v,call,-⟩ := spec_imp_exists (parts_is_empty_spec hp)
      unfold Rep.try_join
      simp only
      cases f <;> cases v <;> simp only [call,bind_ok,Bool.false_eq_true,↓reduceIte]
      all_goals first | exact MergeRun.pure _ | exact top.transfer (by merge_calls) (by merge_calls)
    | Plain g q =>
      obtain ⟨Q,rfl,hq⟩ := repRep_plain hy
      have join := b.join_parts width hp hq count room false
      cases f
      · exact (join.wrap (Rep.Plain g)).transfer (by merge_calls) (by merge_calls)
      · exact (join.wrap (Rep.Plain true)).transfer (by merge_calls) (by merge_calls)

end Lemma.Ir.Execution
