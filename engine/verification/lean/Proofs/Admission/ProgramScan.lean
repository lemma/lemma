module
public import Proofs.Admission.Visits

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir

namespace Lemma.Link.Admission
open HeapSpec plan.admission.evidence

variable {a : ir.annotations.Annotations} {P : Program} {u v : Uses}
  {expressions : Slice U64} {d : Usize} {D : Definition}
  {nodes : List ir.program.Node}

def definitionCost (A : Annotations) (pair : Definition × Nat) : Nat :=
  (pair.1.members.map fun m => (A.member pair.2 m.label).size).sum +
    (pair.1.tables.map fun t =>
      (t.rows.map fun r => (A.size pair.2 t.measure r.name).size).sum).sum

theorem visit_definition {counts : Slice U64} (tab : CountTable a counts) (init : Ledger a P u)
    (defAt : P.definitions[d.val]? = some D)
    {raw : ir.program.Definition} (rep : DefRep nodes raw D)
    (run : u.definition a counts expressions d raw = ok (true,v)) :
    Visited a P u v (fun A => definitionCost A (D,d.val)) := by
  unfold Uses.definition at run
  obtain ⟨⟨w,b,out,valid⟩,first,last⟩ := (bind_eq_ok ..).mp run
  cases valid with
  | false =>
    change w.definition_loop1 b counts expressions d out 0#usize false = _ at last
    rw [Uses.definition_loop1,loop] at last
    simp [Uses.definition_loop1.body,ok.injEq] at last
  | true =>
    obtain ⟨rfl,rfl,members⟩ := visit_members tab init defAt rep first
    have tables := visit_tables tab members.ledger defAt rep last
    simpa [definitionCost] using members.then_visit tables

theorem visit_program {u : Uses} {i : Usize} {valid : Bool}
    {counts : alloc.vec.Vec U64} {p : ir.program.Program}
    (tab : CountTable a (alloc.vec.Vec.deref counts)) (init : Ledger a P u)
    (rep : ProgramRep p P)
    (run : evidence_loop1 p a.nodes a.members a.sizes a.unit_ranks expressions counts
      valid u i = ok (true,v)) :
    Visited a P u v (fun A =>
      (((P.definitions.drop i.val).zipIdx i.val).map (definitionCost A)).sum) := by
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
      obtain ⟨D,get,decl⟩ := forall₂_getElem? rep.1 read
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
        have head := visit_definition tab init (d := i) get decl seen
        have tail := visit_program tab head.ledger rep rest
        obtain ⟨small,same⟩ := List.getElem?_eq_some_iff.mp get
        rw [List.drop_eq_getElem_cons small,same]
        simp only [List.zipIdx_cons,List.map_cons,List.sum_cons]
        rw [hj] at tail
        exact head.then_visit tail
    · simp [more,ok.injEq] at call
      subst step
      cases ok_injective rest
      have le : P.definitions.length ≤ i.val := by rw [← rep.1.length_eq]; scalar_tac
      rw [List.drop_eq_nil_of_le le]
      exact Ledger.skip init
termination_by p.definitions.val.length - i.val
decreasing_by omega

end Lemma.Link.Admission
