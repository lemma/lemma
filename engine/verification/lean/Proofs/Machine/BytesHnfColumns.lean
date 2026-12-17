module
public import Proofs.Machine.BytesHnfGather

/-! Storage of the old pivot array, the replacement under construction and
the appended pivot, including the last column and skipped columns. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QueryHnf Lemma.Link.RoomUnit Lemma.Ir.Hnf Lemma.Link.HeapSpec

namespace Lemma.Machine.HnfBytes

theorem sameRow {x y : Row} {A} (hx : RowRep x.val A) (hy : RowRep y.val A) : x = y := by
  apply (alloc.vec.Vec.eq_iff ..).mpr
  apply List.ext_getElem (hx.length_eq.trans hy.length_eq.symm)
  intro i ix iy
  have lt := ix.trans_eq hx.length_eq
  exact sameEntry ((List.forall₂_iff_get.mp hx).2 i ix lt) ((List.forall₂_iff_get.mp hy).2 i iy lt)

def BasisSpace (n : Nat) (basis : Basis) : Prop :=
  GraphRoom basis.val.length 32 ∧ ∀ p ∈ basis.val, RowSpace n (2 * roomLimbs + 1) p.row

def AboveRun (c w : Usize) (old : Basis) (row : Row) (out : Basis) : Prop :=
  eval.query.hnf.reduced_above old.deref row.deref c w = ok out ∧
  out.val.length = old.val.length ∧ BasisSpace w.val out ∧
  ∀ (i : Nat) (p : eval.query.hnf.Pivot), old.val[i]? = some p → RowSpace w.val roomLimbs p.row ∧
    ∃ d v, DivideSpace p.row row c.val d ∧ MinusSpace w p.row d.quotient row v ∧
      out.val[i]? = some {p with row := v}

theorem aboveRun {c w : Usize} {old : Basis} {row : Row} {D : List Pivot} {A}
    (le : w.val ≤ nameLimit) (lt : c.val < w.val) (count : D.length ≤ c.val)
    (rep : List.Forall₂ PivotRep old.val D) (hr : RowRep row.val A)
    (len : ∀ p ∈ D, p.row.length = w.val) (la : A.length = w.val)
    (rd : ∀ p ∈ D, RowRoomy p.row) (ra : RowRoomy A) (nz : entry A c.val ≠ 0) :
    ∃ out, AboveRun c w old row out ∧ List.Forall₂ PivotRep out.val (reducedAbove w.val c.val D A) := by
  obtain ⟨out,call,ho⟩ := spec_imp_exists (reduced_above_spec old.deref row.deref c w
    (by simpa using rep) (by simpa using hr) la len lt nz ra rd)
  have size := rep.length_eq
  have outLen : out.val.length = D.length := by simpa [reducedAbove] using ho.length_eq
  have each : ∀ (i : Nat) (p : eval.query.hnf.Pivot), old.val[i]? = some p → RowSpace w.val roomLimbs p.row ∧
      ∃ d v, DivideSpace p.row row c.val d ∧ MinusSpace w p.row d.quotient row v ∧
        out.val[i]? = some {p with row := v} := by
    intro i p get
    obtain ⟨P,hP,hc,hp⟩ := Lemma.Link.forall₂_getElem? rep get
    have mem := List.mem_of_getElem? hP
    have lp := len P mem
    have rp := rd P mem
    obtain ⟨d,cost,hq,-⟩ := divideSpace hp hr (by omega) (by omega) rp ra nz
    obtain ⟨v,space,hv⟩ := minusSpace le hp hr lp la rp ra hq
      (roomy_ediv (atRoom rp (by omega)))
    have io : i < out.val.length := by rw [outLen]; exact (List.getElem?_eq_some_iff.mp hP).1
    obtain ⟨Q,hQ,hc',hq'⟩ := Lemma.Link.forall₂_getElem? ho (List.getElem?_eq_getElem io)
    simp only [reducedAbove,List.getElem?_map,hP,Option.map_some,Option.some.injEq] at hQ
    subst Q
    have eq := sameRow hq' hv
    have col := UScalar.eq_of_val_eq (hc'.trans hc.symm)
    refine ⟨rowSpace le lp hp rp,d,v,cost,space,?_⟩
    rw [List.getElem?_eq_getElem io]
    rw [← col,← eq]
  refine ⟨out,⟨call,outLen.trans size.symm,⟨nameRoom (by omega) (by decide),?_⟩,each⟩,ho⟩
  intro t ht
  obtain ⟨i,get⟩ := List.getElem?_of_mem ht
  have io := (List.getElem?_eq_some_iff.mp get).1
  obtain ⟨-,d,v,-,space,eq⟩ := each i _ (List.getElem?_eq_getElem (by omega))
  rw [get,Option.some.injEq] at eq
  rw [eq]
  exact space.2.1

theorem looseRow {n v} (h : RowSpace n roomLimbs v) : RowSpace n (2 * roomLimbs + 1) v := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro x hx
  obtain ⟨le,fit⟩ := h.2.2.2 x hx
  exact ⟨by omega,fit⟩

abbrev ColumnState := Matrix × Basis × Usize

def PivotWork (c w : Usize) (acc : Row) (old next : Basis) : Prop :=
  ∃ x, acc.val[c.val]? = some x ∧
    ((eval.query.hnf.is_zero x = ok true ∧ next = old) ∨
    (eval.query.hnf.is_zero x = ok false ∧ ∃ neg row out,
      eval.query.hnf.is_negative x = ok neg ∧
      (if neg then eval.query.hnf.negated acc.deref w else ok acc) = ok row ∧
      RowSpace w.val roomLimbs row ∧ AboveRun c w old row out ∧
      alloc.vec.Vec.push out {column := c, row := row} = ok next))

def ColumnStep (w : Usize) (count : Nat) (s : ColumnState)
    (r : ControlFlow ColumnState Basis) : Prop :=
  s.1.val.length = count ∧ MatrixSpace w.val s.1 ∧ s.2.1.val.length ≤ s.2.2.val ∧
  BasisSpace w.val s.2.1 ∧ match r with
    | .done t => t = s.2.1
    | .cont t => ∃ init acc, GatherRun s.2.2 w s.1 init acc t.1 ∧
        PivotWork s.2.2 w acc s.2.1 t.2.1

def ColumnsRun (w : Usize) (rest : Matrix) (basis : Basis) : Prop :=
  eval.query.hnf.hnf_loop1 w rest (alloc.vec.Vec.new _) 0#usize = ok basis ∧
  History (fun s : ColumnState => eval.query.hnf.hnf_loop1.body w s.1 s.2.1 s.2.2)
    (ColumnStep w rest.val.length) (rest,alloc.vec.Vec.new _,0#usize) basis ∧
  basis.val.length ≤ w.val ∧ BasisSpace w.val basis

theorem columnsRun {w : Usize} {rest : Matrix} {V} (le : w.val ≤ nameLimit)
    (count : rest.val.length ≤ nameLimit) (rep : QueryHnf.RowsRep rest.val V)
    (len : ∀ a ∈ V, a.length = w.val) (space : MatrixSpace w.val rest)
    (room : RowsRoomy (hnfRows w.val V)) : ∃ basis, ColumnsRun w rest basis := by
  let inv := fun s : ColumnState =>
    s.1.val.length = rest.val.length ∧ MatrixSpace w.val s.1 ∧ s.2.2.val ≤ w.val ∧
    BasisSpace w.val s.2.1 ∧ ∃ R D, QueryHnf.RowsRep s.1.val R ∧
      List.Forall₂ PivotRep s.2.1.val D ∧ D.length ≤ s.2.2.val ∧
      (∀ a ∈ R, a.length = w.val) ∧ (∀ p ∈ D, p.row.length = w.val) ∧
      RowsRoomy (columnsRows w.val s.2.2.val D R)
  suffices run : eval.query.hnf.hnf_loop1 w rest (alloc.vec.Vec.new _) 0#usize ⦃ basis =>
      History (fun s : ColumnState => eval.query.hnf.hnf_loop1.body w s.1 s.2.1 s.2.2)
        (ColumnStep w rest.val.length) (rest,alloc.vec.Vec.new _,0#usize) basis ∧
        (basis.val.length ≤ w.val ∧ BasisSpace w.val basis) ⦄ from spec_imp_exists run
  unfold eval.query.hnf.hnf_loop1
  apply history (fun s : ColumnState => w.val - s.2.2.val) inv
  · rintro ⟨m,old,c⟩ ⟨lm,sm,lc,so,R,D,hm,ho,ld,lr,lp,rr⟩
    dsimp only at lm sm lc so hm ho ld rr ⊢
    have lo := ho.length_eq.le.trans ld
    unfold eval.query.hnf.hnf_loop1.body
    split_ifs with h
    · have lt : c.val < w.val := h
      rw [columnsRows_succ lt] at rr
      obtain ⟨cr,tail⟩ := rowsRoomy_append.mp rr
      obtain ⟨gr,pr⟩ := rowsRoomy_append.mp cr
      obtain ⟨init,acc,others,run,ha,hs,-,ss,ls⟩ :=
        gatherRun le lt (lm.le.trans count) hm lr gr
      let g := gather w.val c.val (zeros w.val) [] R
      have gl := gather_length w.val c.val R (zeros w.val) [] (zeros_length _) (by simp) lr
      obtain ⟨x,ix,hx⟩ := rowRep_get ha (i := c.val) (by rw [gl.1]; exact lt)
      obtain ⟨b,test,hb⟩ := spec_imp_exists (QueryHnf.is_zero_spec hx)
      obtain ⟨k,inc,ki⟩ := spec_imp_exists (usize_add_spec' c (by scalar_tac))
      rw [run.1,bind_ok]
      step with (show eval.query.hnf.hnf_loop1_loop0 w m c init (alloc.vec.Vec.with_capacity _ m.len) 0#usize
        ⦃ a o => a = acc ∧ o = others ⦄ by rw [run.2.1,spec_ok]; exact ⟨rfl,rfl⟩) as ⟨a,o,ea,eo⟩
      subst a o
      rw [(vec_index_usize_eq_ok_iff _ _ _).mpr ix,bind_ok,test,bind_ok]
      cases b with
      | true =>
        have hz := hb.mp rfl
        rw [column_zero hz] at tail
        simp only [↓reduceIte,bind_ok,inc,spec_ok]
        refine ⟨⟨lm,sm,lo,so,init,acc,run,x,ix,.inl ⟨test,rfl⟩⟩,
          ⟨ls.trans lm,ss,?_,so,g.2,D,hs,ho,?_,gl.2,lp,?_⟩,?_⟩
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only; rw [ki]; exact tail
        · omega
      | false =>
        have nz : entry g.1 c.val ≠ 0 := fun eq => Bool.false_ne_true (hb.mpr eq)
        rw [column_pivot nz] at tail
        rw [ite_eq_right nz] at pr
        obtain ⟨ra,rd⟩ := rowsRoomy_cons.mp pr
        have prev : ∀ p ∈ D, RowRoomy p.row :=
          fun p hp => rd p.row (List.mem_map_of_mem hp)
        obtain ⟨neg,sign,hn⟩ := spec_imp_exists (is_negative_spec hx)
        obtain ⟨row,pick,hr⟩ : ∃ row : Row,
            (if neg then eval.query.hnf.negated acc.deref w else ok acc) = ok row ∧
            RowRep row.val (pivotRow w.val c.val g.1) := by
          unfold pivotRow
          by_cases h : neg = true
          · rw [ite_eq_left h,ite_eq_left (hn.mp h)]
            exact spec_imp_exists (negated_spec acc.deref w (ra := g.1) (by simpa using ha)
              (by rw [gl.1]))
          · rw [ite_eq_right h,ite_eq_right (mt hn.mpr h)]
            exact ⟨acc,rfl,ha⟩
        have lrow : (pivotRow w.val c.val g.1).length = w.val := by
          unfold pivotRow; split
          · exact negated_length ..
          · exact gl.1
        have pn : entry (pivotRow w.val c.val g.1) c.val ≠ 0 := by
          unfold pivotRow; split
          · rw [negated,entry_map_range]; simp [lt,nz]
          · exact nz
        have sr := rowSpace le lrow hr ra
        obtain ⟨out,above,hout⟩ := aboveRun le lt ld ho hr lp lrow prev ra pn
        have lout := above.2.1
        have max : w.val ≤ Usize.max := by scalar_tac
        obtain ⟨next,push,val⟩ := push_ok out {column := c, row := row} (by omega)
        have ln : next.val.length = old.val.length + 1 := by simp [val,lout]
        have sn : BasisSpace w.val next := by
          refine ⟨nameRoom (by omega) (by decide),?_⟩
          intro p hp
          rw [val,List.mem_append,List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact above.2.2.1.2 p hp
          · exact looseRow sr
        simp only [Bool.false_eq_true,↓reduceIte,sign,bind_ok,pick,above.1,push,inc,spec_ok]
        refine ⟨⟨lm,sm,lo,so,init,acc,run,x,ix,.inr ⟨test,neg,row,out,sign,pick,sr,above,push⟩⟩,
          ⟨ls.trans lm,ss,?_,sn,g.2,reducedAbove w.val c.val D (pivotRow w.val c.val g.1) ++
            [{column := c.val,row := pivotRow w.val c.val g.1}],hs,?_,?_,gl.2,?_,?_⟩,?_⟩
        · dsimp only; omega
        · dsimp only; rw [val]
          exact List.rel_append hout (.cons ⟨rfl,hr⟩ .nil)
        · simp only [reducedAbove,List.length_map,List.length_append,List.length_singleton]
          omega
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨q,-,rfl⟩ := List.mem_map.mp hp
            exact minusMultiple_length ..
          · rw [List.mem_singleton.mp hp]; exact lrow
        · dsimp only; rw [ki]; exact tail
        · omega
    · rw [spec_ok]
      exact ⟨⟨lm,sm,lo,so,rfl⟩,lo.trans lc,so⟩
  exact ⟨rfl,space,by simp,⟨nameRoom (by simp [alloc.vec.Vec.new]) (by decide),
    by simp [alloc.vec.Vec.new]⟩,V,[],rep,.nil,by simp,len,by simp,room⟩

end Lemma.Machine.HnfBytes
