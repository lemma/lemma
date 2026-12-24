module
public import Proofs.Admission.Visit

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir

namespace Lemma.Link.Admission
open HeapSpec plan.admission.evidence

variable {a : ir.annotations.Annotations} {u v : Uses}
  {counts expressions : Slice U64} {d i : Usize} {valid : Bool}

private theorem target_reference {T : Type} {rows : alloc.vec.Vec T}
    {root : T → Usize} {id : Option Usize} {expr : Usize} {b : ir.annotations.Annotations}
    (read : readTarget a rows root id u counts expressions expr = ok (v,b,valid)) :
    b = a ∧ (valid = true → v.invalid = none →
      u.invalid = none ∧ expr.val < expressions.val.length) := by
  suffices has : b = a ∧ ∃ opt, u.record counts expressions expr opt = ok (valid,v) by
    obtain ⟨eq,opt,run⟩ := has
    refine ⟨eq,?_⟩
    rintro rfl good
    obtain ⟨clean,n,get,_⟩ := (recorded run).occurrences good
    exact ⟨clean,(List.getElem?_eq_some_iff.mp get).choose⟩
  cases id with
  | none =>
    unfold readTarget at read
    obtain ⟨⟨res,out⟩,record,done⟩ := (bind_eq_ok ..).mp read
    cases ok_injective done
    exact ⟨rfl,_,record⟩
  | some j =>
    unfold readTarget at read
    obtain ⟨m,_,rest⟩ := (bind_eq_ok ..).mp read
    obtain ⟨⟨res,out⟩,record,done⟩ := (bind_eq_ok ..).mp rest
    cases ok_injective done
    exact ⟨rfl,_,record⟩

theorem row_references {u : Uses} {i : Usize} {valid : Bool} {raw : ir.program.Table}
    (run : u.table_loop a counts expressions d raw i valid = ok (true,v))
    (clean : v.invalid = none) :
    u.invalid = none ∧ ∀ r ∈ raw.rows.val.drop i.val, r.size.val < expressions.val.length := by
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
      simp only [more,ite_true,vec_index_ok read,bind_ok] at call
      obtain ⟨⟨rank,ranks⟩,ranked,body⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨id,next⟩,mark,record⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨w,b,okRow⟩,seen,after⟩ := (bind_eq_ok ..).mp record
      obtain ⟨sameAnn,ready⟩ := target_reference (a := a) (rows := a.sizes)
        (root := ir.annotations.SizeAnn.root) (id := id) (u := {u with units := next,ranks})
        (counts := counts) (expressions := expressions) (expr := raw.rows.val[i.val].size)
        (v := w) (b := b) (valid := okRow) seen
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
        obtain ⟨before,tail⟩ := row_references rest clean
        obtain ⟨first,head⟩ := ready rfl before
        rw [List.drop_eq_getElem_cons lt,List.forall_mem_cons,← hj]
        exact ⟨first,head,tail⟩
    · simp [more,ok.injEq] at call
      subst step
      cases ok_injective rest
      rw [List.drop_eq_nil_of_le (by scalar_tac)]
      exact ⟨clean,by simp⟩
termination_by raw.rows.val.length - i.val
decreasing_by omega

theorem member_references {u : Uses} {i : Usize} {valid : Bool}
    {raw rawOut : ir.program.Definition} {aOut : ir.annotations.Annotations}
    (run : u.definition_loop0 a counts expressions d raw i valid = ok (v,aOut,rawOut,true))
    (clean : v.invalid = none) :
    aOut = a ∧ rawOut = raw ∧ u.invalid = none ∧
    ∀ m ∈ raw.members.val.drop i.val, m.expr.val < expressions.val.length := by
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
      simp only [more,ite_true,vec_index_ok read,bind_ok] at call
      obtain ⟨⟨id,next⟩,mark,record⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨w,b,okRow⟩,seen,after⟩ := (bind_eq_ok ..).mp record
      obtain ⟨sameAnn,ready⟩ := target_reference (a := a) (rows := a.members)
        (root := ir.annotations.MemberAnn.root) (id := id) (u := {u with members := next})
        (counts := counts) (expressions := expressions) (expr := raw.members.val[i.val].expr)
        (v := w) (b := b) (valid := okRow) seen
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
        obtain ⟨sameA,sameD,before,tail⟩ := member_references rest clean
        obtain ⟨first,head⟩ := ready rfl before
        rw [List.drop_eq_getElem_cons lt,List.forall_mem_cons,← hj]
        exact ⟨sameA,sameD,first,head,tail⟩
    · simp [more,ok.injEq] at call
      subst step
      cases ok_injective rest
      rw [List.drop_eq_nil_of_le (by scalar_tac)]
      exact ⟨rfl,rfl,clean,by simp⟩
termination_by raw.members.val.length - i.val
decreasing_by omega

theorem table_references {u : Uses} {i : Usize} {valid : Bool}
    {raw : ir.program.Definition}
    (run : u.definition_loop1 a counts expressions d raw i valid = ok (true,v))
    (clean : v.invalid = none) :
    u.invalid = none ∧ ∀ t ∈ raw.tables.val.drop i.val,
      ∀ r ∈ t.rows.val, r.size.val < expressions.val.length := by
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
        obtain ⟨before,tail⟩ := table_references rest clean
        obtain ⟨first,head⟩ := row_references (u := u) (d := d) (i := 0#usize) (valid := true)
          (raw := raw.tables.val[i.val]) (a := a) (counts := counts) (expressions := expressions)
          (v := w) seen before
        rw [List.drop_eq_getElem_cons lt,List.forall_mem_cons,← hj]
        exact ⟨first,by simpa using head,tail⟩
    · simp [more,ok.injEq] at call
      subst step
      cases ok_injective rest
      rw [List.drop_eq_nil_of_le (by scalar_tac)]
      exact ⟨clean,by simp⟩
termination_by raw.tables.val.length - i.val
decreasing_by omega

def References (n : Nat) (raw : ir.program.Definition) : Prop :=
  (∀ m ∈ raw.members.val, m.expr.val < n) ∧
  ∀ t ∈ raw.tables.val, ∀ r ∈ t.rows.val, r.size.val < n

theorem definition_references {raw : ir.program.Definition}
    (run : u.definition a counts expressions d raw = ok (true,v)) (clean : v.invalid = none) :
    u.invalid = none ∧ References expressions.val.length raw := by
  unfold Uses.definition at run
  obtain ⟨⟨w,b,out,valid⟩,first,last⟩ := (bind_eq_ok ..).mp run
  cases valid with
  | false =>
    change w.definition_loop1 b counts expressions d out 0#usize false = _ at last
    rw [Uses.definition_loop1,loop] at last
    simp [Uses.definition_loop1.body,ok.injEq] at last
  | true =>
    obtain ⟨mid,rows⟩ := table_references (u := w) (a := b) (raw := out) (d := d)
      (i := 0#usize) (valid := true) (counts := counts) (expressions := expressions) last clean
    obtain ⟨rfl,rfl,start,members⟩ := member_references first mid
    exact ⟨start,by simpa using members,by simpa using rows⟩

theorem program_references {u : Uses} {i : Usize} {valid : Bool}
    {counts : alloc.vec.Vec U64} {p : ir.program.Program}
    (run : evidence_loop1 p a.nodes a.members a.sizes a.unit_ranks expressions counts
      valid u i = ok (true,v)) (clean : v.invalid = none) :
    u.invalid = none ∧ ∀ x ∈ p.definitions.val.drop i.val, References expressions.val.length x := by
  rw [evidence_loop1,loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  cases valid with
  | false =>
    simp [evidence_loop1.body,ok.injEq] at call
    subst step
    simp [ok.injEq] at rest
  | true =>
    simp only [evidence_loop1.body,ite_true] at call
    by_cases more : i < p.definitions.len
    · have lt : i.val < p.definitions.val.length := by scalar_tac
      have read := List.getElem?_eq_getElem lt
      simp only [more,ite_true,vec_index_ok read,bind_ok] at call
      obtain ⟨⟨okDef,w⟩,seen,after⟩ := (bind_eq_ok ..).mp call
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hj : j.val = i.val + 1 := by simpa using eq
      simp only [uncurry,inc,bind_ok,ok.injEq] at after
      subst step
      change evidence_loop1 p a.nodes a.members a.sizes a.unit_ranks expressions counts
        okDef w j = _ at rest
      cases okDef with
      | false =>
        rw [evidence_loop1,loop] at rest
        simp [evidence_loop1.body,ok.injEq] at rest
      | true =>
        obtain ⟨before,tail⟩ := program_references rest clean
        obtain ⟨first,head⟩ := definition_references (u := u) (d := i) (raw := p.definitions.val[i.val])
          (a := a) (counts := alloc.vec.Vec.deref counts) (expressions := expressions) (v := w) seen before
        rw [List.drop_eq_getElem_cons lt,List.forall_mem_cons,← hj]
        exact ⟨first,head,tail⟩
    · simp [more,ok.injEq] at call
      subst step
      cases ok_injective rest
      rw [List.drop_eq_nil_of_le (by scalar_tac)]
      exact ⟨clean,by simp⟩
termination_by p.definitions.val.length - i.val
decreasing_by omega

end Lemma.Link.Admission
