module
public import Proofs.MultiRangeOverlap

/-! The inner sweep visits subsequent starts within the first interval. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir Ir.Execution Lemma.Link.Merge

variable {M : Type} {c : SortHost M} {prior : List Event} {state : M} {limit : Nat}

theorem kd_sweep_following (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members ranges : Slice Usize)
    (p : Usize) (ps : List Usize) (shape : ranges.val = p :: ps)
    (starts order : alloc.vec.Vec Usize) (xs : List Value) (K : Nat)
    (hms : ∀ q ∈ ranges.val, ∀ m ∈ members.val, KdRowAt rows rl q.val m.val)
    (hxs : List.Forall₂ (ValueRep nodes heap) (starts.val.map (·.val)) xs)
    (hxl : xs.length = members.val.length)
    (hxv : ∀ (j : Nat) (hj : j < xs.length) (hj' : j < members.val.length),
      scOf xs[j] = some (kdSt rl p.val members.val[j].val))
    (H : SweepHyp (members.val.map (·.val)) (order.val.map (·.val)) (kdPart rl p.val)
      (kdSt rl p.val) K)
    (i : Usize) (hi : i.val < order.val.length)
    (marked : Slice Bool) (hml : marked.val.length = rows.val.length)
    (live : c.Live limit prior state) :
    eval.keyed.sweep_following c.limbs heap (rows,vs) (members,ranges)
      (starts.slice,order.slice) i marked state ⦃ r =>
      c.Marked limit prior (fun dst => KdSet marked.val dst.val (kdFollowing (members.val.map (·.val))
        (order.val.map (·.val)) (KdIntervals rl ranges.val) i.val order.val.length)) r ⦄ := by
  set ms := members.val.map (·.val) with hmsd
  set ord := order.val.map (·.val) with hordd
  let C := KdIntervals rl ranges.val
  have hp : p ∈ ranges.val := by simp [shape]
  have olen : ord.length = order.val.length := by simp [hordd]
  have hsl : starts.val.length = xs.length := by simpa using hxs.length_eq
  have mx := order.property
  obtain ⟨hrow,hrowAt,hstart⟩ := kd_order_access heap rows rl members p starts order xs K
    (hms p hp) hxs hxl hxv H
  have bound : i.val < ord.length := by omega
  obtain ⟨idx,rowI⟩ := hrow i.val bound
  obtain ⟨inside,position,kept⟩ := hrowAt i.val bound
  rw [rowI] at inside
  have orderSlice : order.slice.val = order.val := rfl
  have startsSlice : starts.slice.val = starts.val := rfl
  have imax : i.val < order.slice.val.length := hi
  unfold eval.keyed.sweep_following
  step as ⟨ix,hix⟩
  change ix = order.val[i.val] at hix
  rw [hix]
  step as ⟨r,hr⟩
  rw [hr]
  step as ⟨row,rrow⟩
  rw [rrow]
  step with kd_key_of_rep rows vs rl hrows _ inside as ⟨a,ha⟩
  rw [← rowI] at ha
  step as ⟨first,hfirst⟩
  unfold eval.keyed.sweep_following_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Slice Bool × M × Usize × Bool) => ord.length - s.2.2.1.val)
    (inv := fun s => c.Live limit prior s.2.1 ∧ i.val < s.2.2.1.val ∧
      s.2.2.1.val ≤ ord.length ∧ KdSet marked.val s.1.val
        (kdFollowing ms ord C i.val (if s.2.2.2 then s.2.2.1.val else ord.length)))
  · rintro ⟨mk,host,j,within⟩ ⟨current,lt,le,marks⟩
    simp only at current lt le marks ⊢
    unfold eval.keyed.sweep_following_loop.body
    dsimp only
    split_ifs with ok more
    · simp only [ok, ↓reduceIte] at marks
      have bj : j.val < ord.length := by rw [olen]; scalar_tac
      have ne : 0 < ranges.val.length := by simp [shape]
      step as ⟨q,hq⟩
      have eq : q = p := by simp [hq,shape]
      rw [eq]
      step with kd_part_rep ha p position as ⟨part,hpart⟩
      obtain ⟨idxJ,rowJ⟩ := hrow j.val bj
      obtain ⟨insideJ,_,_⟩ := hrowAt j.val bj
      obtain ⟨bnd,startRep,scalar⟩ := hstart j.val bj
      step as ⟨ixJ,hixJ⟩
      change ixJ = order.val[j.val] at hixJ
      rw [hixJ]
      step as ⟨start,startEq⟩
      change start = starts.val[order.val[j.val].val] at startEq
      rw [startEq]
      obtain ⟨⟨res,s⟩,call,post⟩ := spec_imp_exists
        (kd_ends_before_spec heap part starts.val[order.val[j.val].val] _ _ _ nodes hpart startRep scalar kept current)
      rw [call]
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases res with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,SortHost.Post,SortHost.Marked] using post
      | Ok ended =>
      obtain ⟨ready,hend⟩ := post
      simp only [bind_ok]
      by_cases hit : ¬ ended = true
      · rw [ite_eq_left hit]
        step as ⟨rJ,hrJ⟩
        rw [hrJ]
        step as ⟨row2,hrow2⟩
        rw [hrow2]
        have insideJ' := insideJ
        rw [rowJ] at insideJ'
        step with kd_key_of_rep rows vs rl hrows _ insideJ' as ⟨b,hb⟩
        rw [← rowJ] at hb
        obtain ⟨⟨res,t⟩,run,result⟩ := spec_imp_exists (kd_remaining_overlap heap rows rl a b ranges
          _ _ ha hb ne (fun q hq => by
            rw [rowI,rowJ]
            exact ⟨hms q hq _ (List.getElem_mem idx),hms q hq _ (List.getElem_mem idxJ)⟩) ready)
        simp only [run,uncurry,bind_ok]
        cases res with
        | Err reason =>
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,SortHost.Post,SortHost.Marked] using result
        | Ok overlap =>
        obtain ⟨there,hoverlap⟩ := result
        have both : overlap = true ↔ C (kdRow ms ord i.val) (kdRow ms ord j.val) := by
          have conflict := (kd_sweep_conf H lt.le bj).mpr (fun e => hit (hend.mpr e))
          rw [hoverlap]
          simp [C,KdIntervals,shape,conflict,← hmsd,← hordd]
        have width : mk.val.length = rows.val.length := marks.1.trans hml
        simp only [bind_ok]
        split_ifs with full
        · rw [rowJ] at insideJ
          step as ⟨left,hleft⟩
          step as ⟨right,hright⟩
          step as ⟨j1,hj1⟩
          refine ⟨there,by omega,by omega,?_,by omega⟩
          simp [hit,hj1,hright,hleft,Slice.set_val_eq]
          erw [← rowI, ← rowJ]
          erw [← rowI] at inside
          erw [← rowJ] at insideJ
          have firstMark := kd_set_mark (M := mk.val) (r := kdRow ms ord i.val)
            (by rw [width]; exact inside)
          have secondMark := kd_set_mark (M := mk.val.set (kdRow ms ord i.val) true)
            (r := kdRow ms ord j.val) (by rw [List.length_set,width]; exact insideJ)
          apply kd_set_congr (kd_set_trans marks (kd_set_trans firstMark secondMark))
          intro x
          rw [kd_following_step lt]
          simp only [kdPair,both.mp full,true_and]
        · step as ⟨j1,hj1⟩
          refine ⟨there,by omega,by omega,?_,by omega⟩
          simp [hit,hj1]
          apply kd_set_congr marks
          intro x
          rw [kd_following_step lt]
          simp [kdPair,← both,full]
      · simp only [hit,↓reduceIte]
        step as ⟨j1,hj1⟩
        refine ⟨ready,by omega,by omega,?_,by omega⟩
        simp only [decide_false,Bool.false_eq_true,↓reduceIte]
        apply kd_set_congr marks
        intro x
        exact (kd_following_stop H bj (hend.mp (by simpa using hit))
          (fun _ _ _ _ _ h => h p hp) x).symm
    · simp only [spec_ok,SortHost.Marked]
      have eq : j.val = ord.length := by rw [olen]; scalar_tac
      exact ⟨current,by simpa [eq,olen] using marks⟩
    · simp only [spec_ok,SortHost.Marked]
      exact ⟨current,by simpa [ok,olen] using marks⟩
  · dsimp only
    refine ⟨live,by omega,by omega,kd_set_refl _ ?_⟩
    simp only [↓reduceIte,hfirst]
    rintro x ⟨j,a,b,_⟩
    omega

end Lemma.Proofs
