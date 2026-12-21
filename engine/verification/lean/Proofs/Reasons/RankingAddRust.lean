module
public import Proofs.Reasons.RankMergeWrite
public import Proofs.Reasons.RankingAdd
public import Proofs.Reasons.RankWrite
public import Proofs.Plan.TypesSame
public import Proofs.Heap.Copy
public import Proofs.Reasons.RankingPaths

/-! `add_one`, `add_found` and `push_found` of
`engine/src/core/plan/ranking_reasons.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

open Classical

private abbrev Failure := plan.ranking_reasons.Found

private def mergeFlag (v : alloc.vec.Vec Usize) (b : Bool) (g : Failure) : Failure :=
  { g with secondary := g.secondary || (decide (g.path.val = v.val) && b) }

/-- The updated prefix keeps its paths and their order. The suffix still
contains the original failures, so an update changes only the current flag. -/
private theorem update_flag (pre rest : List Failure) (x y : Failure) :
    (pre ++ x :: rest).set pre.length y = pre ++ y :: rest := by
  rw [List.set_eq_take_append_cons_drop]
  simp [List.drop_append]

private def Merged (xs : List Failure) (v : alloc.vec.Vec Usize) (b : Bool)
    (out : alloc.vec.Vec Failure) (has : Bool) (i : Usize) : Prop :=
  ∃ pre rest, xs = pre ++ rest ∧ i.val = pre.length ∧
    out.val = pre.map (mergeFlag v b) ++ rest ∧
    (has = true ↔ ∃ g ∈ pre, g.path.val = v.val)

private theorem next_flag {pre rest : List Failure} {v : alloc.vec.Vec Usize}
    {b has : Bool} {i : Usize} {x : Failure} {out : alloc.vec.Vec Failure}
    (seen : has = true ↔ ∃ g ∈ pre, g.path.val = v.val)
    (pos : i.val = pre.length + 1)
    (contents : out.val = pre.map (mergeFlag v b) ++ mergeFlag v b x :: rest) :
    Merged (pre ++ x :: rest) v b out (has || decide (x.path.val = v.val)) i := by
  refine ⟨pre ++ [x], rest, by simp, by simp [pos], by simp [contents], ?_⟩
  simp only [Bool.or_eq_true, seen, decide_eq_true_eq, List.mem_append, List.mem_singleton]
  constructor
  · rintro (⟨g, hg, eq⟩ | eq)
    · exact ⟨g,.inl hg,eq⟩
    · exact ⟨x,.inr rfl,eq⟩
  · rintro ⟨g,hg | rfl,eq⟩
    · exact .inl ⟨g,hg,eq⟩
    · exact .inr eq

private theorem rr_add_one_loop (found : alloc.vec.Vec Failure)
    (f : Failure) :
    plan.ranking_reasons.add_one_loop found f false 0#usize ⦃ r =>
      r.1.val = found.val.map (mergeFlag f.path f.secondary) ∧
      (r.2.1 = f ∧
      (r.2.2 = true ↔ ∃ g ∈ found.val, g.path.val = f.path.val)) ⦄ := by
  unfold plan.ranking_reasons.add_one_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Failure × Bool × Usize) =>
      found.val.length - q.2.2.val)
    (inv := fun q => Merged found.val f.path f.secondary q.1 q.2.1 q.2.2)
  · rintro ⟨o,has,j⟩ ⟨pre,rest,xs,pos,contents,seen⟩
    simp only at pos contents seen ⊢
    unfold plan.ranking_reasons.add_one_loop.body
    cases rest with
    | nil =>
      have done : ¬ j < alloc.vec.Vec.len o := by
        rw [vec_len_lt,contents,pos]
        simp
      simp only [done, ↓reduceIte, spec_ok]
      simpa [xs,contents] using seen
    | cons x rest =>
      have more : j < alloc.vec.Vec.len o := by
        rw [vec_len_lt,contents,pos]
        simp
      have atHead : o.val[j.val]? = some x := by
        rw [contents,pos,List.getElem?_append_right (by simp)]
        simp
      simp only [more, ↓reduceIte, alloc.vec.Vec.index_slice_index, vec_idx j atHead, bind_ok]
      step with Tt_same_ids x.path.deref f.path.deref as ⟨same, eq⟩
      simp only [Lemma.Proofs.deref_val] at eq
      cases same with
      | true =>
        have equal := eq.mp rfl
        simp only [↓reduceIte, vec_idx_mut j atHead, bind_ok, uncurry]
        have lt := (vec_len_lt o j).mp more
        obtain ⟨j1,incStep,inc⟩ := HeapSpec.usize_add_ok (x := j) (y := 1#usize) (by scalar_tac)
        simp only [incStep,bind_ok,spec_ok]
        refine ⟨?_,?_⟩
        swap
        · simp [xs,inc,pos]; omega
        · rw [xs]
          have advance := next_flag (out := o.set j { x with secondary := x.secondary || f.secondary }) (rest := rest) (x := x) (b := f.secondary) seen
            (i := j1) (by simp [inc,pos])
          simp only [equal,decide_true,Bool.or_true] at advance
          apply advance
          rw [alloc.vec.Vec.set_val_eq,contents,pos]
          conv_lhs => arg 2; rw [← List.length_map (f := mergeFlag f.path f.secondary)]
          rw [update_flag]
          simp [mergeFlag,equal]
      | false =>
        have ne : x.path.val ≠ f.path.val := fun h => by cases eq.mpr h
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry]
        have lt := (vec_len_lt o j).mp more
        obtain ⟨j1,incStep,inc⟩ := HeapSpec.usize_add_ok (x := j) (y := 1#usize) (by scalar_tac)
        simp only [incStep,bind_ok,spec_ok]
        refine ⟨?_,?_⟩
        swap
        · simp [xs,inc,pos]; omega
        · rw [xs]
          have advance := next_flag (out := o) (rest := rest) (x := x) (b := f.secondary) seen
            (i := j1) (by simp [inc,pos])
          simp only [ne,decide_false,Bool.or_false] at advance
          apply advance
          simp [contents,mergeFlag,ne]
  · exact ⟨[],found.val,rfl,rfl,rfl,by simp⟩

theorem path_eq_iff {a b : alloc.vec.Vec Usize} :
    a.val = b.val ↔ a.val.map (·.val) = b.val.map (·.val) :=
  ⟨fun h => by rw [h], fun h => rr_ids_inj h⟩


open SC SC.DiscoveryWriter plan.ranking_reasons

abbrev MergeResult (M : Type) := core.result.Result RankFailures eval.storage.Stop × M

def MergeContinues (input : Nat) (final : RankFailures)
    (ordinary : Result (MergeResult Unit))
    (checked : ∀ {M : Type}, Writer M → M → Result (MergeResult M)) : Prop :=
  ∀ {M : Type} (w : Writer M), w.machine.bits = Usize.numBits → (input ≠ 0 → w.invalid) →
    ∀ {out : ReportsVec} {left : MergeResult Unit → Emission Unit} {right : MergeResult M → Emission M},
      (∀ reason state, right (.Err reason,state) = ok (.Err reason,state)) →
      w.Tracks out (left (.Ok final,())) (fun state => right (.Ok final,state)) →
      w.Tracks out (Std.bind ordinary left) (fun state => Std.bind (checked w state) right)

theorem rr_add_one (found : RankFailures) (f : RankFailure)
    (room : found.val.length < 2 * nodeLimit) :
    ∃ r : RankFailures,
      add_one directReports () found f = ok (.Ok r,()) ∧
      MergeContinues 1 r (add_one directReports () found f)
        (fun w state => add_one (plan.reports.ReportBuffer.Blanket w.host) state found f) ∧
      r.val.length ≤ found.val.length + 1 ∧ ∀ fs, FoundRep found.val fs →
        FoundRep r.val (addOne fs (f.path.val.map (·.val), f.secondary)) := by
  unfold plan.ranking_reasons.add_one
  obtain ⟨⟨out,next,has⟩,run,hout,eq,hhas⟩ := spec_imp_exists (rr_add_one_loop found f)
  simp only at hout eq hhas
  subst next
  simp only [run,bind_ok,uncurry]
  have hout' : out.val = found.val.map (fun g =>
      ({ path := g.path, secondary := g.secondary || (decide (g.path.val = f.path.val) &&
        f.secondary) } : plan.ranking_reasons.Found)) := by
    exact hout
  have hhas' : has = true ↔ ∃ g ∈ found.val, g.path.val = f.path.val := by
    exact hhas
  have hlen : out.val.length = found.val.length := by rw [hout']; simp
  by_cases hh : has = true
  · simp only [hh,ite_true]
    refine ⟨out,rfl,?_,by omega,fun fs hfs => ?_⟩
    · intro M w width invalid out left right stops tail
      simpa only [bind_ok] using tail
    unfold FoundRep at hfs ⊢
    subst hfs
    unfold addOne
    have hany : ((found.val.map (fun g => (g.path.val.map (·.val), g.secondary))).any
        (fun g => decide (g.1 = f.path.val.map (·.val)))) = true := by
      obtain ⟨g, hg, hgp⟩ := hhas'.mp hh
      simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq]
      exact ⟨_, ⟨g, hg, rfl⟩, by simp only; rw [hgp]⟩
    simp only [hany, ↓reduceIte, List.append_nil]
    rw [hout', List.map_map, List.map_map]
    apply List.map_congr_left
    intro g hg
    simp only [Function.comp]
    simp only [decide_eq_decide.mpr path_eq_iff]
  · have hf : has = false := by simpa using hh
    subst hf
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcap' : out.val.length < Usize.max := by have := nodeLimit_room; omega
    obtain ⟨r,push,hr⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out f hcap')
    refine ⟨r,?_,?_,by rw [hr]; simp; omega,fun fs hfs => ?_⟩
    · simp [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.rank_failure,
        push,core.result.Result.Insts.CoreOpsTry.branch,uncurry]
    · intro M w width invalid reports left right stops tail
      simp only [Std.bind_assoc]
      apply Writer.Tracks.merge_slot width (invalid (by decide)) out f (by omega) hcap'
      · intros reason state
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,stops]
      intro next wrote
      rw [push,ok.injEq] at wrote
      subst next
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      exact tail
    unfold FoundRep at hfs ⊢
    subst hfs
    unfold addOne
    have hany : ((found.val.map (fun g => (g.path.val.map (·.val), g.secondary))).any
        (fun g => decide (g.1 = f.path.val.map (·.val)))) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq] at hc
      obtain ⟨_, ⟨g', hg', rfl⟩, hp⟩ := hc
      have := hhas'.mpr ⟨g', hg', path_eq_iff.mpr hp⟩
      simp at this
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    rw [hr, hout', List.map_append, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro g hg
    simp only [Function.comp]
    simp only [decide_eq_decide.mpr path_eq_iff]


private theorem add_found_unfold {M : Type} (inst : plan.reports.ReportBuffer M)
    (state : M) (more found : RankFailures) (i : Usize) :
    add_found_loop inst state found more i = (do
      let action ← add_found_loop.body inst state found more i
      match action with
      | .cont t => add_found_loop inst t.1 t.2.1 t.2.2.1 t.2.2.2
      | .done result => ok result) := by
  unfold add_found_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

theorem rr_add_found_loop (more found : RankFailures) (i : Usize)
    (cap : found.val.length + (more.val.length - i.val) < 2 * nodeLimit) :
    ∃ r : RankFailures,
      add_found_loop directReports () found more i = ok (.Ok r,()) ∧
      MergeContinues (more.val.length - i.val) r (add_found_loop directReports () found more i)
        (fun w state => add_found_loop (plan.reports.ReportBuffer.Blanket w.host) state found more i) ∧
      ∀ fs, FoundRep found.val fs → FoundRep r.val (addFound fs
        ((more.val.drop i.val).map (fun g => (g.path.val.map (·.val), g.secondary)))) := by
  by_cases lt : i < more.len
  · have inside := (vec_len_lt more i).mp lt
    let item := more.val[i.val]
    have hit : more.val[i.val]? = some item := List.getElem?_eq_getElem inside
    let empty := {item with path := alloc.vec.Vec.new Usize}
    let rest := more.set i empty
    have read : rest.val[i.val]? = some empty := by
      rw [alloc.vec.Vec.set_val_eq,List.getElem?_set_self]
      exact inside
    have len : rest.val.length = more.val.length := by
      simp only [rest,alloc.vec.Vec.set_val_eq,List.length_set]
    obtain ⟨j,inc,step⟩ := usize_succ i more.val.length inside more.property
    obtain ⟨v,run,first,count,correct⟩ := rr_add_one found item (by omega)
    obtain ⟨result,call,later,finish⟩ := rr_add_found_loop rest v j (by omega)
    refine ⟨result,?_,?_,?_⟩
    · rw [add_found_unfold]
      simp only [add_found_loop.body,lt,ite_true,alloc.vec.Vec.index_mut_slice_index,
        vec_idx_mut i hit,bind_ok,core.mem.swap,uncurry,alloc.vec.Vec.index_slice_index]
      rw [vec_idx i read]
      simp only [empty,bind_ok,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc]
      exact call
    · intro M w width invalid out left right stops tail
      have fail := invalid (by omega)
      rw [add_found_unfold]
      conv => arg -1; ext state; dsimp only; rw [add_found_unfold]
      simp only [add_found_loop.body,lt,ite_true,alloc.vec.Vec.index_mut_slice_index,
        vec_idx_mut i hit,bind_ok,core.mem.swap,uncurry,alloc.vec.Vec.index_slice_index]
      rw [vec_idx i read]
      simp only [bind_ok,empty,Std.bind_assoc]
      apply first w width (fun _ => fail)
      · intros reason state
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,stops]
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc]
      exact later w width (fun _ => fail) stops tail
    · intro fs hfs
      have completed := finish _ (correct fs hfs)
      rw [List.drop_eq_getElem_cons inside]
      simp only [rest,alloc.vec.Vec.set_val_eq,List.drop_set_of_lt (Nat.lt_succ_self i.val),step]
        at completed
      exact completed
  · have endPos : more.val.length ≤ i.val := by
      have := mt (vec_len_lt more i).mpr lt
      omega
    refine ⟨found,?_,?_,?_⟩
    · rw [add_found_unfold]
      simp [add_found_loop.body,lt]
    · intro M w width invalid out left right stops tail
      rw [add_found_unfold]
      conv => arg -1; ext state; dsimp only; rw [add_found_unfold]
      simpa only [add_found_loop.body,lt,ite_false,bind_ok] using tail
    · intro fs hfs
      simpa [List.drop_of_length_le endPos,addFound] using hfs
termination_by more.val.length - i.val
decreasing_by
  simp only [alloc.vec.Vec.set_val_eq,List.length_set]
  omega

/-- `push_found` makes a report of the ranking of each failure. -/
theorem rr_push_found_loop (spot : plan.reports.Spot) (found : Slice plan.ranking_reasons.Found)
    (out : alloc.vec.Vec plan.reports.Report) (i : Usize) (hi : i.val ≤ found.val.length)
    (hcap : out.val.length + (found.val.length - i.val) < Usize.max) :
    plan.ranking_reasons.push_found_loop SC.directReports spot found out () i ⦃ result =>
      ∃ r, result = (.Ok r,()) ∧
      r.val = out.val ++ (found.val.drop i.val).map (fun g =>
        ({ spot := spot, rejection := plan.reports.Rejection.Ranking,
           reason := plan.reports.Reason.Rank g.path, secondary := g.secondary } :
          plan.reports.Report)) ⦄ := by
  unfold plan.ranking_reasons.push_found_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Report × Unit × Usize) => found.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ found.val.length ∧
      out.val ++ (found.val.drop i.val).map (fun g =>
        ({ spot := spot, rejection := plan.reports.Rejection.Ranking,
           reason := plan.reports.Reason.Rank g.path, secondary := g.secondary } :
          plan.reports.Report)) =
      q.1.val ++ (found.val.drop q.2.2.val).map (fun g =>
        ({ spot := spot, rejection := plan.reports.Rejection.Ranking,
           reason := plan.reports.Reason.Rank g.path, secondary := g.secondary } :
          plan.reports.Report)) ∧
      q.1.val.length + (found.val.length - q.2.2.val) < Usize.max)
  · rintro ⟨o, ⟨⟩, j⟩ ⟨hj, hst, hc⟩
    simp only at hj hst hc ⊢
    unfold plan.ranking_reasons.push_found_loop.body
    by_cases hlt : j.val < found.val.length
    · have hlt' : j < Slice.len found := (slice_len_lt found j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨g, hg⟩ : ∃ g, found.val[j.val]? = some g := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [slice_at j hg]
      simp only [bind_ok]
      simp only [SC.Writer.direct_path,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,Std.bind_assoc]
      have hcap' : o.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec o _ hcap' as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      have hdrop : found.val.drop j.val = g :: found.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have := List.getElem?_eq_getElem (l := found.val) (i := j.val) hlt
        rw [hg] at this
        exact congrArg (· :: _) (Option.some.inj this).symm
      refine ⟨by omega, ?_, by rw [ho1]; simp; omega, by omega⟩
      rw [ho1, hj1, hst, hdrop]
      simp
    · have hlt' : ¬ j < Slice.len found := fun h => hlt ((slice_len_lt found j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hd : found.val.drop j.val = [] := List.drop_of_length_le (by omega)
      rw [hd] at hst
      exact ⟨o,rfl,by simpa using hst.symm⟩
  · exact ⟨hi, rfl, hcap⟩

end Lemma.Link
