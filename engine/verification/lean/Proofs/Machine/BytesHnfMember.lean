module
public import Proofs.Machine.BytesHnfColumns

/-! The generated member computation from concrete rows through the
copied target. A failed divisibility test keeps the last row unchanged. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QueryHnf Lemma.Link.RoomUnit Lemma.Ir.Hnf Lemma.Link.HeapSpec

namespace Lemma.Machine.HnfBytes

abbrev Reducing := Row × Bool × Usize

def ReduceStep (w : Usize) (basis : Basis) (s : Reducing)
    (r : ControlFlow Reducing (Row × Bool)) : Prop :=
  RowSpace w.val roomLimbs s.1 ∧ match r with
    | .done t => t = (s.1,s.2.1)
    | .cont t => ∃ p d, basis.val[s.2.2.val]? = some p ∧ RowSpace w.val roomLimbs p.row ∧
        DivideSpace s.1 p.row p.column.val d ∧
        eval.query.hnf.is_zero d.remainder = ok t.2.1 ∧
        (if t.2.1 then MinusSpace w s.1 d.quotient p.row t.1 else t.1 = s.1)

def ReduceRun (w : Usize) (basis : Basis) (y last : Row) (divides : Bool) : Prop :=
  eval.query.hnf.reduces_loop0 basis.deref w y true 0#usize = ok (last,divides) ∧
  History (fun s : Reducing =>
    eval.query.hnf.reduces_loop0.body basis.deref w s.1 s.2.1 s.2.2)
    (ReduceStep w basis) (y,true,0#usize) (last,divides) ∧ RowSpace w.val roomLimbs last

theorem reducesHead {w B A} (h : RowsRoomy (reducesRows w B A)) : RowRoomy A := by
  cases B <;> exact (rowsRoomy_cons.mp h).1

theorem reduceRun {w : Usize} {basis : Basis} {y : Row} {B A}
    (le : w.val ≤ nameLimit) (rep : List.Forall₂ PivotRep basis.val B)
    (valid : BasisOk w.val B) (hy : RowRep y.val A) (len : A.length = w.val)
    (room : RowsRoomy (reducesRows w.val B A)) :
    ∃ last divides, ReduceRun w basis y last divides := by
  let inv := fun s : Reducing => s.2.2.val ≤ B.length ∧ RowSpace w.val roomLimbs s.1 ∧
    (s.2.1 = true → ∃ X, RowRep s.1.val X ∧ X.length = w.val ∧
      RowsRoomy (reducesRows w.val (B.drop s.2.2.val) X))
  suffices run : eval.query.hnf.reduces_loop0 basis.deref w y true 0#usize ⦃ t =>
      History (fun s : Reducing =>
        eval.query.hnf.reduces_loop0.body basis.deref w s.1 s.2.1 s.2.2)
        (ReduceStep w basis) (y,true,0#usize) t ∧ RowSpace w.val roomLimbs t.1 ⦄ by
    obtain ⟨⟨last,d⟩,call,steps,space⟩ := spec_imp_exists run
    exact ⟨last,d,call,steps,space⟩
  have size := rep.length_eq
  have max := basis.property
  unfold eval.query.hnf.reduces_loop0
  apply history (fun s : Reducing => B.length - s.2.2.val + (if s.2.1 then 1 else 0)) inv
  · rintro ⟨x,d,j⟩ ⟨hj,sx,active⟩
    dsimp only at hj sx active ⊢
    unfold eval.query.hnf.reduces_loop0.body
    cases d with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,spec_ok]
      exact ⟨⟨sx,rfl⟩,sx⟩
    | true =>
      simp only [↓reduceIte]
      split_ifs with h
      · have jb : j.val < B.length := by simpa [UScalar.lt_equiv,size] using h
        have jp : j.val < basis.val.length := by omega
        let p := basis.val[j.val]
        have get : basis.deref.val[j.val]? = some p := by
          rw [deref_val]; exact List.getElem?_eq_getElem jp
        obtain ⟨hc,hp⟩ : PivotRep p B[j.val] := (List.forall₂_iff_get.mp rep).2 j.val jp jb
        obtain ⟨lt,nz,lp⟩ := valid _ (List.getElem_mem jb)
        obtain ⟨X,hx,lx,rr⟩ := active rfl
        rw [reducesRows_drop jb] at rr
        obtain ⟨rx,rest⟩ := rowsRoomy_cons.mp rr
        obtain ⟨rp,tail⟩ := rowsRoomy_cons.mp rest
        have sp := rowSpace le lp hp rp
        obtain ⟨div,cost,quot,hr⟩ := divideSpace hx hp (by omega) (by omega) rx rp nz
        have saved := cost
        rw [← hc] at saved
        obtain ⟨f,g,ix,iy,-,-,call,-⟩ := cost
        rw [← hc] at ix iy
        obtain ⟨b,test,hb⟩ := spec_imp_exists (QueryHnf.is_zero_spec hr)
        rw [slice_index_ok get,bind_ok,vec_index_ok ix,bind_ok,vec_index_ok iy,bind_ok,
          call,bind_ok,test,bind_ok]
        cases b with
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte,spec_ok]
          exact ⟨⟨sx,p,div,List.getElem?_eq_getElem jp,sp,saved,test,rfl⟩,
            ⟨hj,sx,by simp⟩,by simp⟩
        | true =>
          have eq := hb.mp rfl
          rw [ite_eq_left eq] at tail
          obtain ⟨r,ms,repR⟩ := minusSpace le hx hp lx lp rx rp quot
            (roomy_ediv (atRoom rx (by omega)))
          obtain ⟨k,inc,ki⟩ := spec_imp_exists (usize_add_spec' j (by omega))
          simp only [↓reduceIte,ms.1,bind_ok,inc,spec_ok]
          have sr := rowSpace le (minusMultiple_length ..) repR (reducesHead tail)
          refine ⟨⟨sx,p,div,List.getElem?_eq_getElem jp,sp,?_,test,ms⟩,
            ⟨?_,sr,fun _ => ⟨_,repR,minusMultiple_length ..,?_⟩⟩,?_⟩
          · exact saved
          · dsimp only; omega
          · dsimp only; rw [ki]; exact tail
          · omega
      · rw [spec_ok]
        exact ⟨⟨sx,rfl⟩,sx⟩
  exact ⟨by simp,rowSpace le len hy (reducesHead room),fun _ =>
    ⟨_,hy,len,by simpa using room⟩⟩

theorem inputRoom {n V} (len : ∀ a ∈ V, List.length a = n)
    (room : RowsRoomy (hnfRows n V)) : RowsRoomy V := by
  by_cases pos : 0 < n
  · unfold hnfRows at room
    rw [columnsRows_succ pos] at room
    have gather := (rowsRoomy_append.mp (rowsRoomy_append.mp room).1).1
    suffices ∀ (R : List (List Int)) A, RowsRoomy (gatherRows n 0 A R) → RowsRoomy R from
      this V _ gather
    intro R
    induction R with
    | nil => exact fun _ _ => rowsRoomy_nil
    | cons a rest ih =>
      intro A hr
      obtain ⟨first,tail⟩ := rowsRoomy_append.mp hr
      exact rowsRoomy_cons.mpr ⟨rowsRoomy_mem first euclidRows_second,ih _ tail⟩
  intro a ha
  have eq := List.eq_nil_of_length_eq_zero ((len a ha).trans (by omega))
  simp [eq]

theorem matrixSpace {m : Matrix} {n R} (le : n ≤ nameLimit) (count : m.val.length ≤ nameLimit)
    (rep : QueryHnf.RowsRep m.val R) (len : ∀ a ∈ R, a.length = n)
    (room : RowsRoomy R) : MatrixSpace n m := by
  refine ⟨nameRoom count (by decide),?_⟩
  intro v hv
  obtain ⟨i,get⟩ := List.getElem?_of_mem hv
  obtain ⟨a,atA,ha⟩ := Lemma.Link.forall₂_getElem? rep get
  have mem := List.mem_of_getElem? atA
  exact rowSpace le (len _ mem) ha (room _ mem)

/-- The private calls belong to the same test, even when it returns false. -/
def MemberStorage (vectors : Matrix) (target : Row) (b : Bool) : Prop :=
  let w := target.deref.len
  eval.query.hnf.member vectors.deref target.deref = ok b ∧
  MatrixSpace w.val vectors ∧ RowSpace w.val roomLimbs target ∧
  ∃ rest basis y last divides,
    eval.query.hnf.hnf_loop0 vectors.deref w (alloc.vec.Vec.with_capacity _ vectors.deref.len) 0#usize = ok rest ∧
    rest = vectors ∧ ColumnsRun w rest basis ∧
    eval.query.hnf.hnf vectors.deref w = ok basis ∧
    eval.query.hnf.reduces basis.deref target.deref w = ok b ∧
    eval.query.hnf.copied target.deref w = ok y ∧ y = target ∧
    ReduceRun w basis y last divides ∧ eval.query.hnf.reduces_loop1 w last divides 0#usize = ok b

theorem memberStorage {vectors : Matrix} {target : Row} {V A b}
    (count : vectors.val.length ≤ nameLimit) (width : target.val.length ≤ nameLimit)
    (rep : QueryHnf.RowsRep vectors.val V) (ht : RowRep target.val A)
    (len : ∀ a ∈ V, a.length = A.length) (room : MemberRoom V A)
    (call : eval.query.hnf.member vectors.deref target.deref = ok b) :
    MemberStorage vectors target b := by
  let w := target.deref.len
  have wa : w.val = A.length := by simp [w,rowRep_length ht]
  have le : w.val ≤ nameLimit := by simpa [w] using width
  have lw : ∀ a ∈ V, a.length = w.val := by rw [wa]; exact len
  have hv : QueryHnf.RowsRep vectors.deref.val V := by simpa using rep
  have hx : RowRep target.deref.val A := by simpa using ht
  have hr : RowsRoomy (hnfRows w.val V) := by rw [wa]; exact room.1
  have ms := matrixSpace le count rep lw (inputRoom lw hr)
  obtain ⟨rest,copy,hrest⟩ := spec_imp_exists (hnf_copy_loop_spec vectors.deref w hv lw
    (alloc.vec.Vec.with_capacity _ vectors.deref.len) 0#usize (by simp) (by simp [QueryHnf.RowsRep,alloc.vec.Vec.with_capacity]))
  have eq : rest = vectors := by
    apply (alloc.vec.Vec.eq_iff ..).mpr
    apply List.ext_getElem (hrest.length_eq.trans rep.length_eq.symm)
    intro i hi hj
    have iv := hi.trans_eq hrest.length_eq
    exact sameRow ((List.forall₂_iff_get.mp hrest).2 i hi iv) ((List.forall₂_iff_get.mp rep).2 i hj iv)
  subst rest
  obtain ⟨basis,cols⟩ := columnsRun le count rep lw ms hr
  have hnfCall : eval.query.hnf.hnf vectors.deref w = ok basis := by
    unfold eval.query.hnf.hnf
    dsimp only
    rw [copy,bind_ok,cols.1]
  have facts := hnf_spec vectors.deref w hv lw hr
  rw [hnfCall,spec_ok] at facts
  have valid : BasisOk w.val (hnf w.val V) := by
    intro p hp
    have h := (hnf_echelon w.val V).2 p hp
    exact ⟨h.1,ne_of_gt h.2.1,facts.2 p hp⟩
  have rr : RowsRoomy (reducesRows w.val (hnf w.val V) (copied w.val A)) := by
    rw [wa]; exact room.2
  obtain ⟨y,cy,hy⟩ := spec_imp_exists (copied_spec target.deref w hx wa.le)
  have ey : y = target := by
    apply sameRow hy
    suffices copied w.val A = A by rw [this]; exact ht
    apply List.ext_getElem ((copied_length ..).trans wa)
    intro i hi hj
    simp [copied,entry_eq hj]
  subst y
  have sy := rowSpace le (copied_length ..) hy (reducesHead rr)
  obtain ⟨last,d,run⟩ := reduceRun le facts.1 valid hy (copied_length ..) rr
  have reduce : eval.query.hnf.reduces basis.deref target.deref w = ok b := by
    unfold eval.query.hnf.member at call
    dsimp only at call
    rw [hnfCall,bind_ok] at call
    exact call
  refine ⟨call,ms,sy,vectors,basis,target,last,d,copy,rfl,cols,hnfCall,reduce,cy,rfl,run,?_⟩
  unfold eval.query.hnf.reduces at reduce
  rw [check_width_spec _ w (by rw [rowRep_length hx,wa]),bind_ok,cy,bind_ok,run.1,bind_ok] at reduce
  exact reduce

end Lemma.Machine.HnfBytes
