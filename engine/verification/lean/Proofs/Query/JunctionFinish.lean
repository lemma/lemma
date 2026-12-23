module
public import Proofs.Query.JunctionPayment

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {g : Gathered}
    {a : ARep} {rs : List Place} {any : Bool}

theorem JunctionRun.prepend {checked : JunctionResult M} {ordinary : JunctionResult Unit}
    {writes : List Event} (fits : Addressable m.bits writes)
    (rest : JunctionRun m live (prior ++ writes) checked ordinary) :
    JunctionRun m live prior checked ordinary := by
  obtain ⟨ys,bill,tail⟩ := rest
  exact ⟨_,fits.append bill,by rwa [← List.append_assoc]⟩

private theorem junction_produced (hw : WfHeap nodes h) (hg : GatheredRep nodes h g a rs any)
    {T : Outcome → Prop} (ha : Exact (Clo T) a)
    (room : h.cells.val.length + 2 ≤ Usize.max) (space : a.size + 2 ≤ Usize.max)
    {hit b : Bool} {h1 : heap.Heap} {g1 : Gathered}
    (call : lists.junction_boolean directBool directIds h g hit b () = ok (.Ok (),h1,g1,())) :
    Grew nodes h h1 1 ∧ ∃ c, GatheredRep nodes h1 g1 c rs (any || hit) ∧
      Exact (Clo (Union T (optionalBool b hit))) c ∧ c.size ≤ a.size := by
  obtain ⟨h',g',c,run,grow,rep,x,s⟩ := junction_boolean_spec hw hg ha room space hit b
  rw [call] at run
  cases ok_injective run
  exact ⟨grow.mono (by split <;> omega),c,rep,x,s⟩

theorem StrictHost.junction_finish (b : StrictHost host m live)
    (merge : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes h) (hg : GatheredRep nodes h g a rs any)
    {T : Outcome → Prop} (ha : Exact (Clo T) a)
    (room : h.cells.val.length + 3 ≤ Usize.max) (space : a.size ≤ bound)
    (enough : bound + 2 ≤ Usize.max) (items : 65536 * 4 < 2 ^ (m.bits - 1))
    (cells : (h.cells.val.length + 2) * 96 < 2 ^ (m.bits - 1))
    (copies : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (ps : Slice outcome.Place) (reps : Slice query.table.Rep)
    (n : Usize) (absorb hit every values violation present : Bool) :
    JunctionRun m live prior
      (lists.junction_results_loop (Lemma.eval.cells.OperandBuffer.Blanket host)
        (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
        h ps reps n absorb g state n hit every values violation present)
      (lists.junction_results_loop directBool directIds directJPlace h ps reps n absorb g ()
        n hit every values violation present) := by
  unfold lists.junction_results_loop
  rw [loop.eq_1,loop.eq_1]
  dsimp only
  simp only [lists.junction_results_loop.body,ge_iff_le,le_refl,↓reduceIte]
  obtain ⟨xs,ax,s,first⟩ := b.junction_boolean merge width here paid hw hg (by omega)
    space enough items (by omega) copies hit absorb
  apply JunctionRun.prepend ax
  rcases first with ⟨h1,g1,call,active,granted,direct⟩ | ⟨reason,h1,g1,call,stop⟩
  case inr =>
    refine ⟨[],by simp [Addressable],s,.inr ⟨reason,h1,g1,?_,by simpa using stop⟩⟩
    simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [call,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨gr1,c1,rep1,x1,s1⟩ := junction_produced hw hg ha (by omega) (by omega) direct
  have heap1 := gr1.2.2.1
  obtain ⟨ys,ay,t,second⟩ := b.junction_boolean merge width active granted gr1.2.1 rep1
    (by omega) (by omega) enough items (by omega) copies (every && values) (decide (¬ absorb = true))
  apply JunctionRun.prepend ay
  rcases second with ⟨h2,g2,call2,alive,pass,direct2⟩ | ⟨reason,h2,g2,call2,stop⟩
  case inr =>
    refine ⟨[],by simp [Addressable],t,.inr ⟨reason,h2,g2,?_,by simpa using stop⟩⟩
    cases every <;> simp only [Bool.true_and,Bool.false_and] at call2 <;>
      simp only [call2,↓reduceIte,Bool.false_eq_true,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] <;> simp
  obtain ⟨gr2,c2,rep2,-,s2⟩ := junction_produced gr1.2.1 rep1 x1 (by omega) (by omega) direct2
  by_cases emit : (every && violation) = true
  case neg =>
    refine ⟨[],by simp [Addressable],t,.inl ⟨h2,g2,?_,by simpa using alive,by simpa using pass,?_⟩⟩
    all_goals
      cases every <;> cases violation <;> simp only [Bool.true_and,Bool.false_and,
        not_true_eq_false] at emit call2 direct2 <;>
        simp only [call2,direct2,uncurry,bind_ok,Bool.false_eq_true,↓reduceIte]
  obtain ⟨he,hv⟩ := Bool.and_eq_true _ _ |>.mp emit
  subst every
  subst violation
  simp only [Bool.true_and] at call2 direct2
  simp only [↓reduceIte,call2,direct2,uncurry,bind_ok]
  obtain ⟨zs,az,u,res⟩ := merge.empty_parts_checked width alive pass
  have start : 16 * 8 < 2 ^ (m.bits - 1) := by omega
  apply JunctionRun.prepend (az.layout (by omega) start)
  rcases res with ⟨parts,cp,active3,paid3,dp⟩ | ⟨reason,cp,stop⟩
  case inr =>
    refine ⟨[],by simp [Addressable],u,.inr ⟨reason,h2,g2,?_,by simpa using stop⟩⟩
    simp [cp,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have partsSpec := parts_empty_spec nodes h2
  rw [dp,spec_ok] at partsSpec
  have rep : RepRep nodes h2 (if present then .Top parts else .Plain true parts)
      (if present then topR else .plain true AParts.empty) := by
    cases present
    · exact ⟨rfl,partsSpec⟩
    · exact partsSpec
  obtain ⟨ws,aw,v,join⟩ := merge.gather_rep width active3 paid3 rep2 rep
    (by
      have z : (if present then topR else ARep.plain true AParts.empty).size = 0 := by
        cases present <;> rfl
      omega)
    enough copies start
  refine ⟨_,aw,v,?_⟩
  rcases join with ⟨dst,write,stay,pass4,ordinary⟩ | ⟨reason,dst,write,stop⟩
  · have dj := direct_join_result ordinary
    refine .inl ⟨h2,dst,?_,stay,pass4,?_⟩
    · cases present <;> simp only [↓reduceIte,Bool.false_eq_true] at write <;>
        simp only [cp,uncurry,bind_ok,↓reduceIte,Bool.false_eq_true,write]
    · cases present <;> simp only [↓reduceIte,Bool.false_eq_true] at dj <;>
        simp only [direct_empty_parts,dp,uncurry,bind_ok,↓reduceIte,Bool.false_eq_true,dj]
  · refine .inr ⟨reason,h2,dst,?_,stop⟩
    cases present <;> simp only [↓reduceIte,Bool.false_eq_true] at write <;>
      simp only [cp,uncurry,bind_ok,↓reduceIte,Bool.false_eq_true,write,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] <;> simp

end Lemma.Ir.Execution
