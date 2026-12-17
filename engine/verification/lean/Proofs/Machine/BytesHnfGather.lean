module
public import Proofs.Machine.BytesHnfRows

/-! The two rows at each Euclidean step and the two matrices during gathering. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QueryHnf Lemma.Link.RoomUnit Lemma.Ir.Hnf Lemma.Link.HeapSpec

namespace Lemma.Machine.HnfBytes

def EuclidStep (c w : Usize) (s : Row × Row) (r : ControlFlow (Row × Row) (Row × Row)) : Prop :=
  RowSpace w.val roomLimbs s.1 ∧ RowSpace w.val roomLimbs s.2 ∧
  match r with
  | .done t => t = s
  | .cont t => t.1 = s.2 ∧ ∃ d, DivideSpace s.1 s.2 c.val d ∧
      MinusSpace w s.1 d.quotient s.2 t.2

def EuclidRun (c w : Usize) (a b u v : Row) : Prop :=
  eval.query.hnf.euclid a b c w = ok (u,v) ∧
  History (fun s => eval.query.hnf.euclid_loop.body c w s.1 s.2) (EuclidStep c w) (a,b) (u,v)

theorem euclidRun {c w : Usize} {a b : Row} {A B}
    (le : w.val ≤ nameLimit) (lt : c.val < w.val) (ha : RowRep a.val A) (hb : RowRep b.val B)
    (la : A.length = w.val) (lb : B.length = w.val)
    (room : RowsRoomy (euclidRows w.val c.val A B)) :
    ∃ u v, EuclidRun c w a b u v ∧ RowRep u.val (euclid w.val c.val A B).1 ∧
      RowRep v.val (euclid w.val c.val A B).2 ∧ RowSpace w.val roomLimbs u ∧
      RowSpace w.val roomLimbs v := by
  let inv := fun s : Row × Row => ∃ X Y, RowRep s.1.val X ∧ RowRep s.2.val Y ∧
    X.length = w.val ∧ Y.length = w.val ∧ RowsRoomy (euclidRows w.val c.val X Y)
  let post := fun t : Row × Row => RowSpace w.val roomLimbs t.1 ∧ RowSpace w.val roomLimbs t.2
  suffices run : eval.query.hnf.euclid a b c w ⦃ t =>
      History (fun s => eval.query.hnf.euclid_loop.body c w s.1 s.2) (EuclidStep c w)
        (a,b) t ∧ post t ⦄ by
    obtain ⟨⟨u,v⟩,call,steps,space⟩ := spec_imp_exists run
    have facts := euclid_rust_spec a b c w ha hb la lb lt room
    rw [call,spec_ok] at facts
    exact ⟨u,v,⟨call,steps⟩,facts.1,facts.2,space⟩
  unfold eval.query.hnf.euclid eval.query.hnf.euclid_loop
  apply history (euclidMeasure c.val) inv
  · rintro ⟨x,y⟩ ⟨X,Y,hx,hy,lx,ly,rr⟩
    dsimp only at hx hy ⊢
    have rx := rowsRoomy_mem rr euclidRows_head
    have ry := rowsRoomy_mem rr euclidRows_second
    have sx := rowSpace le lx hx rx
    have sy := rowSpace le ly hy ry
    obtain ⟨z,iz,hz⟩ := rowRep_get hy (i := c.val) (by omega)
    obtain ⟨zero,test,tz⟩ := spec_imp_exists (QueryHnf.is_zero_spec hz)
    unfold eval.query.hnf.euclid_loop.body
    rw [vec_index_ok iz,bind_ok,test,bind_ok]
    split_ifs with h
    · rw [spec_ok]
      exact ⟨⟨sx,sy,rfl⟩,sx,sy⟩
    have nz : entry Y c.val ≠ 0 := fun eq => h (tz.mpr eq)
    obtain ⟨d,cost,hq,-⟩ := divideSpace hx hy (by omega) (by omega) rx ry nz
    have saved := cost
    obtain ⟨f,g,ix,iy,-,-,div,-⟩ := cost
    rw [iz,Option.some.injEq] at iy
    subst g
    obtain ⟨r,ms,hr⟩ := minusSpace le hx hy lx ly rx ry hq (roomy_ediv (atRoom rx (by omega)))
    rw [vec_index_ok ix,bind_ok,div,bind_ok]
    dsimp only
    rw [ms.1,bind_ok,spec_ok]
    rw [euclidRows_step nz] at rr
    refine ⟨⟨sx,sy,rfl,d,saved,ms⟩,⟨Y,_,hy,hr,ly,minusMultiple_length ..,
      (rowsRoomy_cons.mp rr).2⟩,?_⟩
    obtain ⟨t,it,ht⟩ := rowRep_get hr (i := c.val) (by rw [minusMultiple_length]; exact lt)
    simp only [euclidMeasure,it,iz,ht.2.2,hz.2.2]
    exact natAbs_remainder_lt _ _ _ _ nz
  exact ⟨A,B,ha,hb,la,lb,room⟩

def MatrixSpace (n : Nat) (m : Matrix) : Prop :=
  GraphRoom m.val.length 24 ∧ ∀ v ∈ m.val, RowSpace n roomLimbs v

abbrev Gathering := Row × Matrix × Usize

def GatherStep (c w : Usize) (rest : Matrix) (s : Gathering)
    (r : ControlFlow Gathering (Row × Matrix)) : Prop :=
  s.2.1.val.length = s.2.2.val ∧ MatrixSpace w.val s.2.1 ∧ RowSpace w.val roomLimbs s.1 ∧
  match r with
  | .done t => t = (s.1,s.2.1)
  | .cont t => ∃ v b, rest.val[s.2.2.val]? = some v ∧ RowSpace w.val roomLimbs v ∧
      EuclidRun c w s.1 v t.1 b ∧ alloc.vec.Vec.push s.2.1 b = ok t.2.1

def GatherRun (c w : Usize) (rest : Matrix) (init acc : Row) (others : Matrix) : Prop :=
  eval.query.hnf.zeros w = ok init ∧
  eval.query.hnf.hnf_loop1_loop0 w rest c init (alloc.vec.Vec.with_capacity _ rest.len) 0#usize = ok (acc,others) ∧
  History (fun s : Gathering => eval.query.hnf.hnf_loop1_loop0.body w rest c s.1 s.2.1 s.2.2)
    (GatherStep c w rest) (init,alloc.vec.Vec.with_capacity _ rest.len,0#usize) (acc,others)

theorem gatherRun {c w : Usize} {rest : Matrix} {R}
    (le : w.val ≤ nameLimit) (lt : c.val < w.val) (count : rest.val.length ≤ nameLimit)
    (rep : RowsRep rest.val R) (len : ∀ a ∈ R, a.length = w.val)
    (room : RowsRoomy (gatherRows w.val c.val (zeros w.val) R)) :
    ∃ init acc others, GatherRun c w rest init acc others ∧
      RowRep acc.val (gather w.val c.val (zeros w.val) [] R).1 ∧
      RowsRep others.val (gather w.val c.val (zeros w.val) [] R).2 ∧
      RowSpace w.val roomLimbs acc ∧ MatrixSpace w.val others ∧
      others.val.length = rest.val.length := by
  obtain ⟨init,zero,hz⟩ := spec_imp_exists (QueryHnf.zeros_spec w)
  have size := rep.length_eq
  have limit := rest.property
  let inv := fun s : Gathering => s.2.2.val ≤ R.length ∧ s.2.1.val.length = s.2.2.val ∧
    MatrixSpace w.val s.2.1 ∧ ∃ A, RowRep s.1.val A ∧ A.length = w.val ∧
      RowsRoomy (gatherRows w.val c.val A (R.drop s.2.2.val))
  let post := fun t : Row × Matrix => RowSpace w.val roomLimbs t.1 ∧ MatrixSpace w.val t.2 ∧
    t.2.val.length = rest.val.length
  suffices run : eval.query.hnf.hnf_loop1_loop0 w rest c init (alloc.vec.Vec.with_capacity _ rest.len) 0#usize ⦃ t =>
      History (fun s : Gathering => eval.query.hnf.hnf_loop1_loop0.body w rest c s.1 s.2.1 s.2.2)
        (GatherStep c w rest) (init,alloc.vec.Vec.with_capacity _ rest.len,0#usize) t ∧ post t ⦄ by
    obtain ⟨⟨acc,others⟩,call,steps,space⟩ := spec_imp_exists run
    have facts := gather_loop_spec w rest c rep len lt init (alloc.vec.Vec.with_capacity _ rest.len) 0#usize
      (xo := []) (by simp) hz (by simp [QueryHnf.RowsRep,alloc.vec.Vec.with_capacity]) (zeros_length ..)
      (by simp) (by simpa using room) (by simp [alloc.vec.Vec.with_capacity,← size])
    rw [call,spec_ok] at facts
    simp only [UScalar.ofNatCore_val_eq,List.drop_zero] at facts
    exact ⟨init,acc,others,⟨zero,call,steps⟩,facts.1,facts.2.1,space⟩
  unfold eval.query.hnf.hnf_loop1_loop0
  apply history (fun s : Gathering => R.length - s.2.2.val) inv
  · rintro ⟨a,o,j⟩ ⟨hj,lo,os,A,ha,la,rr⟩
    dsimp only at hj lo os ha rr ⊢
    unfold eval.query.hnf.hnf_loop1_loop0.body
    dsimp only
    split_ifs with h
    · have hlt : j.val < rest.val.length := h
      have jr : j.val < R.length := by omega
      let v := rest.val[j.val]
      have hv : RowRep v.val R[j.val] := (List.forall₂_iff_get.mp rep).2 j.val hlt jr
      rw [gatherRows_drop jr] at rr
      obtain ⟨er,tail⟩ := rowsRoomy_append.mp rr
      have lb := len _ (List.getElem_mem jr)
      have sa := rowSpace le la ha (rowsRoomy_mem er euclidRows_head)
      have sv := rowSpace le lb hv (rowsRoomy_mem er euclidRows_second)
      obtain ⟨u,b,e,hu,-,-,sb⟩ := euclidRun le lt ha hv la lb er
      obtain ⟨next,push,val⟩ := push_ok o b (by omega)
      obtain ⟨k,inc,ki⟩ := spec_imp_exists (usize_add_spec' j (by omega))
      have get : rest.val[j.val]? = some v := List.getElem?_eq_getElem hlt
      rw [vec_index_ok get,bind_ok,row_clone_eq,bind_ok,e.1,bind_ok]
      step with (show alloc.vec.Vec.push o b ⦃ r => r = next ⦄ by rw [push,spec_ok]) as ⟨o1,eq⟩
      subst o1
      rw [inc,bind_ok,spec_ok]
      have ln : next.val.length = k.val := by simp [val,ki,lo]
      refine ⟨⟨lo,os,sa,v,b,get,sv,e,push⟩,⟨?_,ln,⟨nameRoom (by dsimp only; omega) (by decide),?_⟩,
        _,hu,(euclid_length (col := c.val) la lb).1,?_⟩,?_⟩
      · dsimp only; omega
      · intro x hx
        rw [val,List.mem_append,List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact os.2 x hx
        · exact sb
      · dsimp only; rw [ki]; exact tail
      · dsimp only; omega
    · have stop : j.val = R.length := by scalar_tac
      rw [stop,List.drop_length,gatherRows_nil] at rr
      have sa := rowSpace le la ha (rowsRoomy_cons.mp rr).1
      rw [spec_ok]
      exact ⟨⟨lo,os,sa,rfl⟩,sa,os,lo.trans (stop.trans size.symm)⟩
  exact ⟨by simp,rfl,⟨nameRoom (by simp [alloc.vec.Vec.with_capacity]) (by decide),
    by simp [alloc.vec.Vec.with_capacity]⟩,_,hz,zeros_length _,by simpa using room⟩

end Lemma.Machine.HnfBytes
