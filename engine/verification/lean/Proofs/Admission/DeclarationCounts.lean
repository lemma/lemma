module
public import Proofs.Admission.DeclarationFields
public import Proofs.Heap.Same
public import Proofs.Admission.NodeParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

open ControlFlow plan.admission.declarations

open plan.admission
private abbrev CounterState := Counts × Usize × Option Invalid

private def scanBody {T : Type} (xs : alloc.vec.Vec T)
    (visit : Counts → T → Result (Option Invalid × Counts)) (s : CounterState) :
    Result (ControlFlow CounterState (Option Invalid × Counts)) := do
  let (c,i,err) := s
  if core.option.Option.is_none err then
    if i < xs.len then
      let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) xs i
      let (e,next) ← visit c x
      let j ← i + 1#usize
      ok (cont (next,j,e))
    else ok (done (err,c))
  else ok (done (err,c))

private theorem scan_counts {T : Type} (xs : alloc.vec.Vec T)
    (visit : Counts → T → Result (Option Invalid × Counts))
    (good : T → Prop) (tabs rows : T → Nat)
    (adds : ∀ c x next, visit c x = ok (none,next) →
      next.tables.val = c.tables.val + tabs x ∧ next.rows.val = c.rows.val + rows x ∧ good x)
    {c out : Counts} (i : Usize) {err : Option Invalid}
    (call : loop (scanBody xs visit) (c,i,err) = ok (none,out)) :
    err = none ∧ out.tables.val = c.tables.val + ((xs.val.drop i.val).map tabs).sum ∧
    out.rows.val = c.rows.val + ((xs.val.drop i.val).map rows).sum ∧
    ∀ x ∈ xs.val.drop i.val, good x := by
  rw [loop] at call
  obtain ⟨step,body,rest⟩ := (bind_eq_ok ..).mp call
  cases err with
  | some e =>
    change ok (done (some e,c)) = ok step at body
    cases ok_injective body
    cases ok_injective rest
  | none =>
    by_cases more : i < xs.len
    · have lt : i.val < xs.val.length := by scalar_tac
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hj : j.val = i.val + 1 := by simpa using eq
      simp only [scanBody,uncurry,core.option.Option.is_none,ite_true,more,
        vec_index_ok (List.getElem?_eq_getElem lt),bind_ok] at body
      obtain ⟨⟨e,next⟩,one,h⟩ := (bind_eq_ok ..).mp body
      simp only [uncurry,inc,bind_ok,ok.injEq] at h
      subst step
      obtain ⟨rfl,tab,row,tail⟩ := scan_counts xs visit good tabs rows adds (c := next)
        (out := out) j (err := e) rest
      obtain ⟨t,r,g⟩ := adds _ _ _ one
      rw [List.drop_eq_getElem_cons lt,List.forall_mem_cons,← hj]
      simp only [List.map_cons,List.sum_cons]
      exact ⟨trivial,by omega,by omega,g,tail⟩
    · simp [scanBody,uncurry,core.option.Option.is_none,more,ok.injEq] at body
      subst step
      cases ok_injective rest
      rw [List.drop_eq_nil_of_le (by scalar_tac)]
      simp
termination_by xs.val.length - i.val
decreasing_by omega

def TableFields (t : ir.program.Table) : Prop :=
  t.measure.val < nameLimit ∧ t.rows.val.length < nameLimit ∧
  ∀ r ∈ t.rows.val, r.name.val < nameLimit

theorem table_count (c : Counts) (t : ir.program.Table) (out : Counts)
    (run : c.table t = ok (none,out)) :
    out.tables.val = c.tables.val + 0 ∧ out.rows.val = c.rows.val + t.rows.val.length ∧
    TableFields t := by
  unfold Counts.table at run
  obtain ⟨_,_,rest⟩ := (bind_eq_ok ..).mp run
  split at rest
  · cases ok_injective rest
  obtain ⟨n,add,checks⟩ := (bind_eq_ok ..).mp rest
  simp only [input_named,bind_ok,decide_eq_true_eq] at checks
  split at checks
  · split at checks
    · obtain ⟨b,rows,done⟩ := (bind_eq_ok ..).mp checks
      cases b with
      | false => cases ok_injective done
      | true =>
        cases ok_injective done
        exact ⟨rfl,(usize_add_eq_ok.mp add).2,by assumption,by scalar_tac,row_checks rows⟩
    · cases ok_injective checks
  · cases ok_injective checks

def DefinitionFields (d : ir.program.Definition) : Prop :=
  members d = ok true ∧ ∀ t ∈ d.tables.val, TableFields t

def rowCount (d : ir.program.Definition) : Nat :=
  (d.tables.val.map fun t => t.rows.val.length).sum

theorem definition_count (c : Counts) (d : ir.program.Definition) (out : Counts)
    (run : c.definition d = ok (none,out)) :
    out.tables.val = c.tables.val + d.tables.val.length ∧
    out.rows.val = c.rows.val + rowCount d ∧ DefinitionFields d := by
  unfold Counts.definition at run
  obtain ⟨b,good,rest⟩ := (bind_eq_ok ..).mp run
  cases b with
  | false => cases ok_injective rest
  | true =>
    simp only [ite_true] at rest
    obtain ⟨_,_,test⟩ := (bind_eq_ok ..).mp rest
    split at test
    · cases ok_injective test
    obtain ⟨n,add,looped⟩ := (bind_eq_ok ..).mp test
    have spec := scan_counts d.tables Counts.table TableFields (fun _ => 0)
      (fun t => t.rows.val.length) table_count (c := {c with tables := n}) (out := out)
      0#usize (err := none) looped
    simp at spec
    obtain ⟨tab,rows,all⟩ := spec
    exact ⟨tab.trans (usize_add_eq_ok.mp add).2,rows,good,all⟩

theorem definition_checks {p : ir.program.Program} {out : Counts}
    (call : count p ⟨0#usize,0#usize⟩ = ok (none,out)) :
    out.tables.val = (p.definitions.val.map fun d => d.tables.val.length).sum ∧
    out.rows.val = (p.definitions.val.map rowCount).sum ∧
    ∀ d ∈ p.definitions.val, DefinitionFields d := by
  have spec := scan_counts p.definitions Counts.definition DefinitionFields
    (fun d => d.tables.val.length) rowCount definition_count (c := ⟨0#usize,0#usize⟩)
    (out := out) 0#usize (err := none) call
  simpa using spec

end Lemma.Link.Admission
