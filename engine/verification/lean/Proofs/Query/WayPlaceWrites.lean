module
public import Proofs.Query.DecisionUnion
public import Proofs.Query.WalkDirect

/-! A walk through the ways copies its starting set, then grows two
different sets. A refusal keeps the writes of both sets in visit order. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.Link.WorldEnsure Lemma.eval PlanRoom QueryTable Lemma.eval.query.table Lemma.eval.query.ways

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound n : Nat} {ws : Ways}

def WayRun (m : Machine) (live : M → List Event → Prop) (prior : List Event) (bound : Nat)
    (checked : Result (core.result.Result Unit storage.Stop × IdSet × M))
    (direct : Result (core.result.Result Unit storage.Stop × IdSet × Unit)) : Prop :=
  ∃ writes, MergeWrites bound writes ∧ ∃ next,
    (∃ dst, checked = ok (.Ok (),dst,next) ∧ live next (prior ++ writes) ∧
      Passed m (prior ++ writes) ∧ direct = ok (.Ok (),dst,())) ∨
    ∃ reason dst, checked = ok (.Err reason,dst,next) ∧ GrowthStop m (prior ++ writes) reason

theorem WayRun.append {a direct checked} (bill : MergeWrites bound a)
    (run : WayRun m live (prior ++ a) bound checked direct) :
    WayRun m live prior bound checked direct := by
  obtain ⟨xs,paid,s,h⟩ := run
  exact ⟨_,.append bill paid,s,by rw [← List.append_assoc]; exact h⟩

theorem MergeHost.way_set (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {x y : IdSet} {xs ys : List Nat} (left : IdSetRep x xs) (right : IdSetRep y ys)
    (count : xs.length + ys.length ≤ bound) (room : bound + 2 ≤ Usize.max) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ changed dst, IdSet.try_insert_all (table.IndexBuffer.Blanket host)
        x y state = ok (.Ok changed,dst,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes) ∧ IdSet.try_insert_all directIds x y () =
          ok (.Ok changed,dst,()) ∧ IdSetRep dst (idUnion xs ys)) ∨
      ∃ reason dst, IdSet.try_insert_all (table.IndexBuffer.Blanket host)
        x y state = ok (.Err reason,dst,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨w,bill,t,run⟩ := b.decision_rows width here paid left (other := y) 0#usize false
    (by simpa [idSetRep_length right] using count) room
  refine ⟨w,bill,t,?_⟩
  rcases run with ⟨ch,dst,h,alive,pass,base⟩ | stop
  · have post := idSet_insert_all_loop_spec (xs := xs) (i := 0#usize)
      (by simpa [idUnion] using left) right (by omega) (by simp) false (by simp)
    rw [base,spec_ok] at post
    exact .inl ⟨ch,dst,h,alive,pass,base,post.2⟩
  · exact .inr stop

theorem MergeHost.way_loop {state : M} {prior : List Event} (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hw : WaysWf ws n) (places : n + n ≤ bound) (ways : ws.ways.val.length * 2 ≤ bound)
    (room : bound + 2 ≤ Usize.max) {into met : IdSet} {xs ys : List Nat}
    (hx : IdSetRep into xs) (px : ∀ i ∈ xs, i < n) (hy : IdSetRep met ys)
    (py : ∀ i ∈ ys, i < ws.ways.val.length) (i : Usize) :
    WayRun m live prior bound
      (Ways.try_places_loop (table.IndexBuffer.Blanket host) ws into state met i)
      (Ways.try_places_loop directIds ws into () met i) := by
  unfold Ways.try_places_loop
  conv in (loop _ (into,state,met,i)) => rw [loop.eq_1]
  conv in (loop _ (into,(),met,i)) => rw [loop.eq_1]
  simp only [Ways.try_places_loop.body]
  by_cases done : i ≥ met.items.len
  · exact ⟨[],.empty,state,.inl ⟨into,by simp [done],by simpa using here,
      by simpa using paid,by simp [done]⟩⟩
  have lt : i.val < met.items.val.length := by scalar_tac
  have pick := List.getElem?_eq_getElem lt
  have key := List.mem_of_getElem? pick
  have valid := py _ (by rw [← hy.1]; exact List.mem_map.mpr ⟨_,key,rfl⟩ :
    met.items.val[i.val].val ∈ ys)
  have get := List.getElem?_eq_getElem valid
  obtain ⟨⟨os,ho,po⟩,bs,hb,pb⟩ := hw _ _ get
  have earlier : ∀ k ∈ bs, k < ws.ways.val.length := fun k h => (pb k h).trans valid
  have nx := nodup_lt_length hx.2.1 px
  have ny := nodup_lt_length hy.2.1 py
  have no := nodup_lt_length ho.2.1 po
  have nb := nodup_lt_length hb.2.1 earlier
  obtain ⟨w1,bill1,s1,⟨ch,dst,ins,h1,p1,base1,rep1⟩ | ⟨why,dst,ins,stop⟩⟩ :=
    b.way_set width here paid hx ho (by omega) room
  case inr =>
    refine ⟨w1,bill1,s1,.inr ⟨why,dst,?_,stop⟩⟩
    simp only [done,ite_false,bind_ok,vec_index_ok pick,vec_index_ok get,ins,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]; simp
  refine WayRun.append bill1 ?_
  simp only [done,ite_false,vec_index_ok pick,vec_index_ok get,ins,base1,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w2,bill2,s2,⟨more,next,add,h2,p2,base2,rep2⟩ | ⟨why,next,add,stop⟩⟩ :=
    b.way_set width h1 p1 hy hb (by omega) room
  case inr =>
    refine ⟨w2,bill2,s2,.inr ⟨why,dst,?_,stop⟩⟩
    simp [add,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have size := idSetRep_length hy
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by simpa using eq
  refine WayRun.append bill2 ?_
  simp only [add,base2,uncurry,bind_ok,inc]
  exact b.way_loop width h2 p2 hw places ways room rep1
    (fun z hz => (mem_idUnion.mp hz).elim (px z) (po z)) rep2
    (fun z hz => (mem_idUnion.mp hz).elim (py z) (earlier z)) j
termination_by ws.ways.val.length - i.val
decreasing_by omega

theorem MergeHost.way_places (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hw : WaysWf ws n) (places : n + n ≤ bound) (ways : ws.ways.val.length * 2 ≤ bound)
    (room : bound + 2 ≤ Usize.max) {into src : IdSet} {xs ys : List Nat}
    (hx : IdSetRep into xs) (px : ∀ i ∈ xs, i < n) (hy : IdSetRep src ys)
    (py : ∀ i ∈ ys, i < ws.ways.val.length) :
    WayRun m live prior bound
      (Ways.try_places (table.IndexBuffer.Blanket host) ws src into state)
      (Ways.try_places directIds ws src into ()) := by
  have ny := nodup_lt_length hy.2.1 py
  have count : src.items.val.length ≤ bound := by rw [idSetRep_length hy]; omega
  unfold Ways.try_places
  obtain ⟨writes,bill,t,⟨dst,copy,alive,pass,direct⟩ | ⟨reason,copy,stop⟩⟩ :=
    b.decision_copy width here paid src count room
  · obtain ⟨out,call,rep⟩ := spec_imp_exists (idSet_copy_spec hy (by omega))
    simp only [copy,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    rw [WorldStorage.try_copy_eq,call,bind_ok,ok.injEq] at direct
    cases direct
    exact WayRun.append bill (b.way_loop width alive pass hw places ways room hx px rep py 0#usize)
  · refine ⟨writes,bill,t,.inr ⟨reason,into,?_,stop⟩⟩
    simp [copy,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Ir.Execution
