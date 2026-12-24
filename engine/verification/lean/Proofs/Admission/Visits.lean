module
public import Proofs.Admission.Visit

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir

namespace Lemma.Link.Admission
open HeapSpec plan.admission.evidence

variable {a : ir.annotations.Annotations} {P : Program} {u v : Uses}
  {counts expressions : Slice U64} {d : Usize} {D : Definition}
  {nodes : List ir.program.Node} {i : Usize} {valid : Bool}

theorem visit_rows {u : Uses} {i : Usize} {valid : Bool} (tab : CountTable a counts) (init : Ledger a P u)
    (defAt : P.definitions[d.val]? = some D)
    {t : Table} (table : t ∈ D.tables) {raw : ir.program.Table}
    (rep : TableRep nodes raw t)
    (run : u.table_loop a counts expressions d raw i valid = ok (true,v)) :
    Visited a P u v (fun A => ((t.rows.drop i.val).map fun r =>
      (A.size d.val t.measure r.name).size).sum) := by
  rw [Uses.table_loop,loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  cases valid with
  | false =>
    simp [Uses.table_loop.body,ok.injEq] at call
    subst step
    simp [ok.injEq] at rest
  | true =>
    simp only [Uses.table_loop.body,ite_true] at call
    by_cases more : i < raw.rows.len
    · have lt : i.val < raw.rows.val.length := by scalar_tac
      have read := List.getElem?_eq_getElem lt
      obtain ⟨r,get,rr⟩ := forall₂_getElem? rep.2 read
      simp only [more,ite_true,vec_index_ok read,bind_ok] at call
      obtain ⟨⟨rank,ranks⟩,ranked,body⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨id,next⟩,mark,record⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨w,b,okRow⟩,seen,after⟩ := (bind_eq_ok ..).mp record
      obtain ⟨sameAnn,ready⟩ := unit_visited tab init defAt table (List.mem_of_getElem? get)
        rep.1.1 (raw := raw.rows.val[i.val]) rr.1.1 ranked mark
        (v := w) (b := b) (valid := okRow) (expressions := expressions) seen
      subst b
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hj : j.val = i.val + 1 := by simpa using eq
      simp only [uncurry,inc,bind_ok,ok.injEq] at after
      subst step
      change w.table_loop _ counts expressions d raw j okRow = _ at rest
      cases okRow with
      | false =>
        rw [Uses.table_loop,loop] at rest
        simp [Uses.table_loop.body,ok.injEq] at rest
      | true =>
        have head := ready rfl
        have tail := visit_rows tab head.ledger defAt table rep rest
        obtain ⟨small,same⟩ := List.getElem?_eq_some_iff.mp get
        rw [List.drop_eq_getElem_cons small,same]
        simp only [List.map_cons,List.sum_cons]
        rw [hj] at tail
        exact head.then_visit tail
    · simp [more,ok.injEq] at call
      subst step
      cases ok_injective rest
      have le : t.rows.length ≤ i.val := by rw [← rep.2.length_eq]; scalar_tac
      rw [List.drop_eq_nil_of_le le]
      exact Ledger.skip init
termination_by raw.rows.val.length - i.val
decreasing_by omega

theorem visit_tables {u : Uses} {i : Usize} {valid : Bool} (tab : CountTable a counts) (init : Ledger a P u)
    (defAt : P.definitions[d.val]? = some D)
    {raw : ir.program.Definition}
    (rep : DefRep nodes raw D)
    (run : u.definition_loop1 a counts expressions d raw i valid = ok (true,v)) :
    Visited a P u v (fun A => ((D.tables.drop i.val).map fun t =>
      (t.rows.map fun r => (A.size d.val t.measure r.name).size).sum).sum) := by
  rw [Uses.definition_loop1,loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  cases valid with
  | false =>
    simp [Uses.definition_loop1.body,ok.injEq] at call
    subst step
    simp [ok.injEq] at rest
  | true =>
    simp only [Uses.definition_loop1.body,ite_true] at call
    by_cases more : i < raw.tables.len
    · have lt : i.val < raw.tables.val.length := by scalar_tac
      have read := List.getElem?_eq_getElem lt
      obtain ⟨r,get,rr⟩ := forall₂_getElem? rep.2.2 read
      simp only [more,ite_true,vec_index_ok read,bind_ok] at call
      obtain ⟨⟨okRow,w⟩,seen,after⟩ := (bind_eq_ok ..).mp call
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hj : j.val = i.val + 1 := by simpa using eq
      simp only [uncurry,inc,bind_ok,ok.injEq] at after
      subst step
      change w.definition_loop1 a counts expressions d raw j okRow = _ at rest
      cases okRow with
      | false =>
        rw [Uses.definition_loop1,loop] at rest
        simp [Uses.definition_loop1.body,ok.injEq] at rest
      | true =>
        have head := visit_rows tab init defAt (List.mem_of_getElem? get) rr
          (i := 0#usize) (valid := true) (expressions := expressions) (v := w) seen
        have tail := visit_tables tab head.ledger defAt rep rest
        obtain ⟨small,same⟩ := List.getElem?_eq_some_iff.mp get
        rw [List.drop_eq_getElem_cons small,same]
        simp only [List.map_cons,List.sum_cons]
        rw [hj] at tail
        simpa using head.then_visit tail
    · simp [more,ok.injEq] at call
      subst step
      cases ok_injective rest
      have le : D.tables.length ≤ i.val := by rw [← rep.2.2.length_eq]; scalar_tac
      rw [List.drop_eq_nil_of_le le]
      exact Ledger.skip init
termination_by raw.tables.val.length - i.val
decreasing_by omega

theorem visit_members {u : Uses} {i : Usize} {valid : Bool} (tab : CountTable a counts) (init : Ledger a P u)
    (defAt : P.definitions[d.val]? = some D)
    {raw rawOut : ir.program.Definition} {aOut : ir.annotations.Annotations}
    (rep : DefRep nodes raw D)
    (run : u.definition_loop0 a counts expressions d raw i valid = ok (v,aOut,rawOut,true)) :
    aOut = a ∧ rawOut = raw ∧
    Visited a P u v (fun A => ((D.members.drop i.val).map fun m =>
      (A.member d.val m.label).size).sum) := by
  rw [Uses.definition_loop0,loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  cases valid with
  | false =>
    simp [Uses.definition_loop0.body,ok.injEq] at call
    subst step
    simp [ok.injEq] at rest
  | true =>
    simp only [Uses.definition_loop0.body,ite_true] at call
    by_cases more : i < raw.members.len
    · have lt : i.val < raw.members.val.length := by scalar_tac
      have read := List.getElem?_eq_getElem lt
      obtain ⟨r,get,rr⟩ := forall₂_getElem? rep.1 read
      simp only [more,ite_true,vec_index_ok read,bind_ok] at call
      obtain ⟨⟨id,next⟩,mark,record⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨w,b,okRow⟩,seen,after⟩ := (bind_eq_ok ..).mp record
      obtain ⟨sameAnn,ready⟩ := member_visited tab init defAt (List.mem_of_getElem? get)
        (raw := raw.members.val[i.val]) rr.1.1 mark
        (v := w) (b := b) (valid := okRow) (expressions := expressions) seen
      subst b
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hj : j.val = i.val + 1 := by simpa using eq
      simp only [uncurry,inc,bind_ok,ok.injEq] at after
      subst step
      change w.definition_loop0 _ counts expressions d raw j okRow = _ at rest
      cases okRow with
      | false =>
        rw [Uses.definition_loop0,loop] at rest
        simp [Uses.definition_loop0.body,ok.injEq] at rest
      | true =>
        have head := ready rfl
        obtain ⟨sameA,sameD,tail⟩ := visit_members tab head.ledger defAt rep rest
        refine ⟨sameA,sameD,?_⟩
        obtain ⟨small,same⟩ := List.getElem?_eq_some_iff.mp get
        rw [List.drop_eq_getElem_cons small,same]
        simp only [List.map_cons,List.sum_cons]
        rw [hj] at tail
        exact head.then_visit tail
    · simp [more,ok.injEq] at call
      subst step
      cases ok_injective rest
      have le : D.members.length ≤ i.val := by rw [← rep.1.length_eq]; scalar_tac
      rw [List.drop_eq_nil_of_le le]
      exact ⟨rfl,rfl,Ledger.skip init⟩
termination_by raw.members.val.length - i.val
decreasing_by omega

end Lemma.Link.Admission
