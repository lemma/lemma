module

public import Proofs.Query.JunctionFlags
public import Proofs.Query.RuleTry

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldMono (repRep_mono)
open Lemma.Link.WorldEnsure (from_halt)

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem direct_join_result {g dst : eval.query.astep.Gathered} {r : eval.query.table.Rep}
    (call : Lemma.Link.QueryLists.directJoinRep g r = ok dst) :
    eval.query.astep.Gathered.try_join_rep directIds g r () = ok (.Ok (),dst,()) := by
  unfold Lemma.Link.QueryLists.directJoinRep at call
  obtain ⟨⟨a,next,⟨⟩⟩,run,eq⟩ := (bind_eq_ok ..).mp call
  cases a <;> simp [uncurry,plan.types.copied] at eq
  subst_vars
  exact run

abbrev directBool := plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer

def optionalBool (b possible : Bool) (o : Outcome) : Prop :=
  possible = true ∧ o = .val (.bool b)

theorem junction_boolean_spec {g : eval.query.astep.Gathered} {A : ARep}
    {rs : List Place} {any : Bool} {T : Outcome → Prop}
    (hw : WfHeap nodes heap) (hg : GatheredRep nodes heap g A rs any)
    (hA : Exact (Clo T) A) (room : heap.cells.val.length + 2 ≤ Usize.max)
    (sz : A.size + 2 ≤ Usize.max) (hit b : Bool) :
    ∃ h g' C, eval.query.astep.lists.junction_boolean directBool directIds heap g hit b () =
        ok (.Ok (),h,g',()) ∧ Grew nodes heap h (if hit then 1 else 0) ∧
        GatheredRep nodes h g' C rs (any || hit) ∧
        Exact (Clo (Union T (optionalBool b hit))) C ∧ C.size ≤ A.size := by
  unfold eval.query.astep.lists.junction_boolean
  cases hit with
  | false =>
    refine ⟨heap,g,A,rfl,Grew.refl hw,by simpa using hg,?_,le_refl _⟩
    exact union_none hA (by simp [optionalBool])
  | true =>
    obtain ⟨⟨bv,h⟩,call,growth,hb⟩ := spec_imp_exists (value_bool_spec heap b hw room)
    have hg' := gatheredRep_mono growth.1 hg
    obtain ⟨g',join,C,hC,hx,hs⟩ := spec_imp_exists (gathered_join_rep_spec growth.2.1 hg'
      (r := .Single bv) (B := .single (.bool b)) hb (by rw [single_size]; omega)
      hA (single_bool_exact b))
    refine ⟨h,g',C,?_,growth,by simpa using hC,?_,by simpa [single_size] using hs⟩
    · simp only [↓reduceIte, plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.boolean,
        call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,direct_join_result join]
    · exact exact_congr (fun o => clo_congr (fun x => by simp [RecordJoin.Union,optionalBool]) o) hx

theorem JunctionFlags.any_output {w : Late.World} {b : Bool} {R : Place → ARec}
    {sc : List Place} {n m : Nat} {hit every values violation present : Bool}
    (h : JunctionFlags w b R sc n m m hit every values violation present)
    (hl : sc.length ≤ n) (hm : junctionReads b (sc.map fun ρ => (R ρ).rep) = m) :
    (∃ o, JRust w b R sc n o) ↔
      hit = true ∨ (every && values) = true ∨ (every && violation) = true := by
  constructor
  · rintro ⟨o, ho⟩
    rw [h.outputs hl hm] at ho
    tauto
  · rintro (hh | hv | hf)
    · exact ⟨_,(h.outputs hl hm _).mpr (.inl ⟨hh,rfl⟩)⟩
    · exact ⟨_,(h.outputs hl hm _).mpr (.inr (.inl ⟨hv,rfl⟩))⟩
    · obtain ⟨o,ho⟩ := h.causes.1.mp (Bool.and_eq_true _ _ |>.mp hf).2
      exact ⟨o,(h.outputs hl hm _).mpr (.inr (.inr ⟨hf,ho⟩))⟩

abbrev directJPlace := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place

theorem junction_done {g : eval.query.astep.Gathered} {A : ARep}
    {rs : List Place} {any : Bool} {T : Outcome → Prop}
    (hw : WfHeap nodes heap) (hg : GatheredRep nodes heap g A rs any)
    (hA : Exact (Clo T) A) (room : heap.cells.val.length + 3 ≤ Usize.max)
    (sz : A.size + 2 ≤ Usize.max)
    {w : Late.World} {b : Bool} {R : Place → ARec} {sc : List Place}
    {n : Nat} {m : Usize} {hit every values violation present : Bool}
    (flags : JunctionFlags w b R sc n m.val m.val hit every values violation present)
    (hl : sc.length ≤ n) (hm : junctionReads b (sc.map fun ρ => (R ρ).rep) = m.val)
    (ps : Slice eval.outcome.Place) (reps : Slice eval.query.table.Rep) :
    ∃ h g' C, eval.query.astep.lists.junction_results_loop.body directBool directIds
        directJPlace heap ps reps m b g () m hit every values violation present =
        ok (done (.Ok (),h,g',())) ∧ Grew nodes heap h (n + 1) ∧
        GatheredRep nodes h g' C rs g'.any ∧
        Exact (Clo (Union T (JRust w b R sc n))) C ∧ C.size ≤ A.size ∧
        (g'.any = true ↔ any = true ∨ ∃ o, JRust w b R sc n o) := by
  obtain ⟨h1,g1,C1,run1,grow1,rep1,x1,s1⟩ := junction_boolean_spec hw hg hA (by omega)
    sz hit b
  have grow : Grew nodes heap h1 n := by
    refine grow1.mono ?_
    cases e : hit <;> simp
    by_contra! hz
    have hs : sc = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hh := flags.reached
    simp [hs,e] at hh
  obtain ⟨h2,g2,C2,run2,grow2,rep2,x2,s2⟩ := junction_boolean_spec grow1.2.1 rep1 x1
    (by have := grow1.2.2.1; split at this <;> omega) (by omega) (every && values) (!b)
  have gr : Grew nodes heap h2 (n + 1) := (grow.trans grow2).mono (by split <;> omega)
  have neg : decide (¬ b = true) = (!b) := by cases b <;> rfl
  have ga := rep2.2.2
  have iff := flags.any_output hl hm
  by_cases hv : (every && violation) = true
  · obtain ⟨p,hp,hpr⟩ := spec_imp_exists (parts_empty_spec nodes h2)
    have hvr : RepRep nodes h2 (if present then .Top p else .Plain true p)
        (if present then topR else .plain true AParts.empty) := by
      cases present
      · exact ⟨rfl,hpr⟩
      · exact hpr
    have hvs : (if present then topR else ARep.plain true AParts.empty).size = 0 := by
      cases present <;> rfl
    obtain ⟨g3,run3,C3,rep3,x3,s3⟩ := spec_imp_exists (gathered_join_rep_spec gr.2.1 rep2 hvr
      (by omega) x2 (flags.causes.2.2 (Bool.and_eq_true _ _ |>.mp hv).2))
    refine ⟨h2,g3,C3,?_,gr,?_,?_,by omega,?_⟩
    · have join := direct_join_result run3
      obtain ⟨he,hf⟩ := Bool.and_eq_true _ _ |>.mp hv
      cases present <;> simp only [he, Bool.true_and,↓reduceIte,Bool.false_eq_true] at join run2
        <;> simp only [eval.query.astep.lists.junction_results_loop.body, ge_iff_le, le_refl,
          ↓reduceIte,run1,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          he,hf,neg,run2,direct_empty_parts,hp,Bool.false_eq_true,join]
    · rw [rep3.2.2]; exact rep3
    · exact exact_congr (fun o => clo_congr (fun u => by
        simp only [RecordJoin.Union,flags.outputs hl hm]
        simp only [optionalBool,hv,true_and]
        tauto) o) x3
    · simp [iff,hv,rep3.2.2]
  · refine ⟨h2,g2,C2,?_,gr,?_,?_,by omega,?_⟩
    · cases every <;> cases violation <;>
        simp only [Bool.true_and,Bool.false_and,not_true_eq_false] at hv run2 <;>
        simp only [eval.query.astep.lists.junction_results_loop.body,
          ge_iff_le,le_refl,↓reduceIte,run1,bind_ok,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,neg,run2,Bool.false_eq_true]
    · rw [ga]; exact rep2
    · exact exact_congr (fun o => clo_congr (fun u => by
        simp only [RecordJoin.Union,flags.outputs hl hm]
        simp only [optionalBool,hv]
        tauto) o) x2
    · rw [iff,ga,Bool.or_eq_true,Bool.or_eq_true]
      tauto

end Lemma.Link.QueryLists
