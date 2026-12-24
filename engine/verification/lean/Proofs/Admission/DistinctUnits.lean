module
public import Proofs.Admission.Targets
public import Proofs.Encode.New

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec TableSpec eval.table Encode plan.admission.declarations

variable {M : Type} {host : eval.storage.Storage M} {s f : M}

def unitKeys (t : KeyTable) : List (Usize × Usize) :=
  t.entries.val.map fun e => (e.key.1,e.key.2.1)

structure UnitScan (before after : KeyTable) (pairs : List (Usize × Usize)) : Prop where
  valid : WfKeyTable after
  bound : after.entries.val.length ≤ before.entries.val.length + pairs.length
  covers : ∀ x ∈ unitKeys before ++ pairs, x ∈ unitKeys after

theorem UnitScan.then_scan {a b c : KeyTable} {xs ys : List (Usize × Usize)}
    (first : UnitScan a b xs) (second : UnitScan b c ys) : UnitScan a c (xs ++ ys) := by
  refine ⟨second.valid,?_,?_⟩
  · have := first.bound
    have := second.bound
    rw [List.length_append]
    omega
  · intro x hx
    apply second.covers
    rw [← List.append_assoc,List.mem_append] at hx
    exact List.mem_append.mpr (hx.imp (first.covers x) id)

theorem UnitScan.empty {a : KeyTable} (wf : WfKeyTable a) : UnitScan a a [] :=
  ⟨wf,le_rfl,by simp⟩

theorem insert_unit (law : KeepsCells host) {a b : KeyTable} {m n : Usize} {added : Bool}
    (wf : WfKeyTable a) (room : a.entries.val.length + 1 ≤ Usize.max)
    (call : KeyTable.try_insert host a (m,n,0#usize) 0#usize s = ok (.Ok added,b,f)) :
    UnitScan a b [(m,n)] := by
  have inserted := insert_result law call
  obtain ⟨⟨flag,out⟩,run,effect,valid⟩ := spec_imp_exists
    (insert_spec' a (m,n,0#usize) 0#usize wf (fun _ => room))
  rw [inserted,ok.injEq,Prod.mk.injEq] at run
  obtain ⟨rfl,rfl⟩ := run
  rcases effect with ⟨_,_,append⟩ | ⟨_,⟨entry,mem,key⟩,rfl⟩
  · exact ⟨valid,by simp [append],by simp [unitKeys,append]⟩
  · refine ⟨valid,by simp,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with mem | last
    · exact mem
    · obtain rfl := List.mem_singleton.mp last
      exact List.mem_map.mpr ⟨entry,mem,by simp [key]⟩

theorem table_scan {s : M} (law : KeepsCells host) {a b : KeyTable} {t : ir.program.Table}
    (i : Usize) (wf : WfKeyTable a)
    (room : a.entries.val.length + ((rowPairs t).drop i.val).length ≤ Usize.max)
    (run : table_units_loop host s a t i = ok (.Ok (),f,b)) :
    UnitScan a b ((rowPairs t).drop i.val) := by
  rw [table_units_loop,loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  by_cases more : i < t.rows.len
  · have lt : i.val < t.rows.val.length := by scalar_tac
    obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by simpa using eq
    simp only [table_units_loop.body,more,ite_true,vec_index_ok (List.getElem?_eq_getElem lt),
      bind_ok] at call
    obtain ⟨⟨result,next,mid⟩,one,after⟩ := (bind_eq_ok ..).mp call
    cases result with
    | Err =>
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,ok.injEq] at after
      subst step
      cases ok_injective rest
    | Ok added =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc,ok.injEq] at after
      subst step
      have split : (rowPairs t).drop i.val =
          [(t.measure,t.rows.val[i.val].name)] ++ (rowPairs t).drop j.val := by
        rw [hj,rowPairs,← List.map_drop,List.drop_eq_getElem_cons lt,List.map_cons,← List.map_drop]
        rfl
      rw [split,List.length_append,List.length_singleton] at room
      have head := insert_unit law wf (by omega) one
      have size := head.bound
      simp only [List.length_singleton] at size
      rw [split]
      exact head.then_scan (table_scan law (t := t) (s := mid) j head.valid (by omega) rest)
  · simp [table_units_loop.body,more,ok.injEq] at call
    subst step
    cases ok_injective rest
    rw [List.drop_eq_nil_of_le (by rw [rowPairs_length]; scalar_tac)]
    exact UnitScan.empty wf
termination_by t.rows.val.length - i.val
decreasing_by omega

theorem definition_scan {s : M} (law : KeepsCells host) {a : KeyTable} {d : ir.program.Definition}
    {b : KeyTable} (i : Usize) (wf : WfKeyTable a)
    (room : a.entries.val.length + (tablesPairs (d.tables.val.drop i.val)).length ≤ Usize.max)
    (run : definition_units_loop host s a d i = ok (.Ok (),f,b)) :
    UnitScan a b (tablesPairs (d.tables.val.drop i.val)) := by
  rw [definition_units_loop,loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  by_cases more : i < d.tables.len
  · have lt : i.val < d.tables.val.length := by scalar_tac
    obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by simpa using eq
    simp only [definition_units_loop.body,more,ite_true,vec_index_ok (List.getElem?_eq_getElem lt),
      bind_ok] at call
    obtain ⟨⟨result,mid,next⟩,one,after⟩ := (bind_eq_ok ..).mp call
    cases result with
    | Err =>
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,ok.injEq] at after
      subst step
      cases ok_injective rest
    | Ok =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc,ok.injEq] at after
      subst step
      have split : tablesPairs (d.tables.val.drop i.val) = rowPairs d.tables.val[i.val] ++ tablesPairs (d.tables.val.drop j.val) := by
        rw [hj,List.drop_eq_getElem_cons lt]
        rfl
      rw [split,List.length_append] at room
      have head : UnitScan a next (rowPairs d.tables.val[i.val]) := by
        apply table_scan law (s := s) (f := mid) (t := d.tables.val[i.val]) 0#usize wf _ one
        simp
        omega
      have size := head.bound
      rw [split]
      exact head.then_scan (definition_scan law (d := d) (s := mid) j head.valid (by omega) rest)
  · simp [definition_units_loop.body,more,ok.injEq] at call
    subst step
    cases ok_injective rest
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact UnitScan.empty wf
termination_by d.tables.val.length - i.val
decreasing_by omega

theorem distinct_scan {s : M} (law : KeepsCells host) {a : KeyTable} {p : ir.program.Program}
    {n : Usize} (i : Usize) (wf : WfKeyTable a)
    (room : a.entries.val.length + (defsPairs (p.definitions.val.drop i.val)).length ≤ Usize.max)
    (run : distinct_units_loop host s p a i = ok (.Ok n,f)) :
    ∃ b, UnitScan a b (defsPairs (p.definitions.val.drop i.val)) ∧ b.entries.val.length = n.val := by
  rw [distinct_units_loop,loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  by_cases more : i < p.definitions.len
  · have lt : i.val < p.definitions.val.length := by scalar_tac
    obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by simpa using eq
    simp only [distinct_units_loop.body,more,ite_true,vec_index_ok (List.getElem?_eq_getElem lt),
      bind_ok] at call
    obtain ⟨⟨result,mid,next⟩,one,after⟩ := (bind_eq_ok ..).mp call
    cases result with
    | Err =>
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,ok.injEq] at after
      subst step
      cases ok_injective rest
    | Ok =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc,ok.injEq] at after
      subst step
      have split : defsPairs (p.definitions.val.drop i.val) = tablesPairs p.definitions.val[i.val].tables.val ++ defsPairs (p.definitions.val.drop j.val) := by
        rw [hj,List.drop_eq_getElem_cons lt]
        rfl
      rw [split,List.length_append] at room
      have head : UnitScan a next (tablesPairs p.definitions.val[i.val].tables.val) := by
        apply definition_scan law (s := s) (f := mid) (d := p.definitions.val[i.val]) 0#usize wf _ one
        simp
        omega
      have size := head.bound
      rw [split]
      obtain ⟨b,tail,count⟩ := distinct_scan law (p := p) (s := mid) j head.valid (by omega) rest
      exact ⟨b,head.then_scan tail,count⟩
  · simp [distinct_units_loop.body,more,ok.injEq] at call
    subst step
    cases ok_injective rest
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact ⟨a,UnitScan.empty wf,by simp⟩
termination_by p.definitions.val.length - i.val
decreasing_by omega

end Lemma.Link.Admission
