module
public import Proofs.Query.SizeStep
public import Proofs.Query.SearchChecked
public import Proofs.Query.WorldAStepRun

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {look : eval.query.astep.Look} {heap : eval.heap.Heap} {ps : List Place}
    {R : Place → ARec} {place : eval.outcome.Place} {π : Place} {mode : eval.query.astep.Mode}
    {fixedR : List eval.outcome.Entry} {F : List Entry} {N W L C : Nat}

/-- Every operand in the actual search memo is either fixed or has a
witness in the corresponding rule run. The same list bound pays for both. -/
theorem RuleBounds.search_operand (B : RuleBounds w₀ A S N W L C)
    (P : SearchAt w A look heap ps R place π mode fixedR F)
    (seen : Searched w w₀ A S π (modeOf' mode) ps F)
    {fs : List LFrame} {h : eval.heap.Heap} {memo : eval.outcome.Memo}
    (node : NodeAt P.loop fs h memo)
    {q : Place} {o : Outcome} (read : Memo.ofEntries (nodeEntries F fs) q = some o) :
    o.listLen ≤ L := by
  have trial := run_trial (fixed_trial P seen) (node_run P seen fs node.reach)
  rw [← ofEntries_node] at read
  obtain ⟨e,mem,rfl,rfl⟩ := Lists.kd_ofEntries_exists read
  exact B.list (trial.made e mem) (trial.tries e mem)

open Lemma.eval QueryTable eval.query.astep

/-- Byte limits at entry. The heap allowance includes the initial heap,
the work of the search and any supplied value at the target. -/
structure SearchLimits (ctx : Ctx) (π : Place) (bits : Nat) (word loc dense witness : Usize)
    (base fixed pending N L U : Nat) : Prop where
  program : planWork ctx.prog ctx.ann ≤ U
  request : ctx.requestIndex ≤ U
  layout : ∃ E, StepLayout bits E U ∧ π ∈ E.map (·.place)
  capacity : base + N + suppliedCost ctx π ≤ U
  operands : L * (ctx.prog.maxKey + 1) ≤ U
  count : 3 * U + 7 ≤ Usize.max
  cells : (3 * U + 6) * 96 < 2 ^ (bits - 1)
  items : max 65536 (U + 1) * 16 < 2 ^ (bits - 1)
  places : (3 * U + 5) * loc.val < 2 ^ (bits - 1)
  pool : (N + 3 + 3 * base) * witness.val < 2 ^ (bits - 1)
  memo : (fixed + N + 1) * dense.val < 2 ^ (bits - 1)
  words : max 16 (4 * (fixed + N + 1)) * word.val < 2 ^ (bits - 1)
  pendingBytes : (pending + N) * loc.val < 2 ^ (bits - 1)

/-- The visited part of the tree and its next step fit the allowance
for the whole tree. No branch pays for the maximum size at every node. -/
theorem RuleBounds.search_space (B : RuleBounds w₀ A S N W L C)
    (P : SearchAt w A look heap ps R place π mode fixedR F)
    (seen : Searched w w₀ A S π (modeOf' mode) ps F)
    (made : Late.MadeP w A S π)
    {bits U : Nat} {word loc dense witness : Usize} {more : alloc.vec.Vec outcome.Place}
    (limits : SearchLimits w.ctx π bits word loc dense witness heap.cells.val.length
      fixedR.length more.val.length N L U) :
    SearchSpace P bits word loc dense witness more U := by
  classical
  obtain ⟨finite,cost⟩ := B.runs (seen.seen.made made) (fixed_trial P seen)
  have tree := (treeCost_le P seen finite).trans cost
  have grow := node_grow P seen
  have capacity := limits.capacity
  have count := nodeCount_le P.loop (nodeCost w₀.ctx π F)
  have alternatives : ∀ r ∈ look.reps.reps.val, repLen r ≤ 3 * heap.cells.val.length := by
    intro r hr
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hr
    obtain ⟨ρ,_,rep⟩ := Lemma.Ir.forall₂_getElem? P.reps.2 hi
    exact WorldEnsure.repLen_le rep
  refine ⟨limits.program,limits.request,limits.layout,?_,?_,?_,limits.items,?_,?_,?_,?_⟩
  · intro h memo c g ms table k paid
    obtain ⟨d,charged,_,_,le,_⟩ := paid _ grow
    have := charged.size
    change h.cells.val.length ≤ heap.cells.val.length + d at this
    omega
  · intro fs h memo node q o read
    exact (Nat.mul_le_mul_right _ (B.search_operand P seen node read)).trans limits.operands
  · have := limits.cells
    omega
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.memo
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.words
  · intro fs h memo c g ms table k dst result node inv paid hr hm hp call kept fit
    obtain ⟨d,charged,reads,miss,le,before⟩ := paid _ grow
    obtain ⟨frames,path,live,_⟩ := inv.2.1 rfl
    have facts := live_facts P.hyp.wit live
    have active : path ∈ nodes P.loop := ⟨live.2.2.2.1,facts.2.2.2.2.1.2⟩
    have past := before rfl
    rw [live_place live] at past
    have room := (past_next (nodeCost w₀.ctx π F) active).1.trans tree
    obtain ⟨added,_,out⟩ := (grow path h memo active.1 inv.1 facts.2.2.1 facts.2.2.2.1).out call
    have base := charged.size
    change h.cells.val.length ≤ heap.cells.val.length + d at base
    have endSize := added.size
    change dst.cells.val.length ≤ h.cells.val.length + nodeCost w₀.ctx π F path at endSize
    have top := limits.cells
    refine ⟨3 * U + 5,limits.count,by omega,?_,?_,by omega,limits.cells,by omega,
      limits.places,?_,?_,?_⟩
    · intro a prev any rep
      have := WorldEnsure.repRep_size rep.1
      omega
    · rintro v o rs rfl rep
      have raw : v.val.length ≤ nodeCost w₀.ctx π F path := out.1
      have := rep.length_eq
      have := List.Sublist.length_le (List.dedup_sublist (l := rs))
      omega
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.items
    · intro r hr
      have := alternatives r hr
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.pool
    · intro ρ member ws len nonempty
      obtain ⟨rep,mem,output⟩ := Lemma.Ir.FFold.forall₂_right_mem P.reps.2 member
      have n := (witnesses_len output w.ctx ρ (modeOf' mode)).trans
        (Nat.add_le_add_left (alternatives rep mem) 3)
      change ws.val.length = (AbsStep.witnesses w.ctx ρ (R ρ).rep (modeOf' mode)).length at len
      obtain ⟨pool,entries⟩ := live_len live active
      change memo.entries.val.length ≤ fixedR.length + nodeCount P.loop at entries
      have pos : c.places.val.length ≤ nodeCount P.loop := by
        rw [live.1.1,List.length_map,live.2.2.1.length_eq]
        exact (frames_le active.1 active.2).2
      have size : ws.deref.val.length = ws.val.length := by simp [alloc.vec.Vec.deref]
      constructor
      · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.pool
      · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.places
      · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.words
      · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.memo
      · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.words
  · intro h memo c g ms table k final paid
    obtain ⟨d,_,_,miss,le,_⟩ := paid _ grow
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limits.pendingBytes

end Lemma.Size
