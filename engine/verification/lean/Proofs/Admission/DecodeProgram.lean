module
public import Proofs.Admission.DecodeDefinitions
public import Proofs.Admission.ProgramScan

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

theorem definition_totals {ns : List ir.program.Node} {ds : List ir.program.Definition}
    {xs : List Definition} (rel : List.Forall₂ (DefRep ns) ds xs) :
    (ds.map fun d => d.tables.val.length).sum = (xs.map fun D => D.tables.length).sum ∧
    (ds.map rowCount).sum = (xs.map fun D => (D.tables.map fun t => t.rows.length).sum).sum := by
  induction rel with
  | nil => exact ⟨rfl,rfl⟩
  | cons h _ ih =>
    simp only [List.map_cons,List.sum_cons,ih.1,ih.2,h.2.2.length_eq]
    exact ⟨trivial,congrArg (· + _) (table_rows_sum h.2.2)⟩

structure Decoded (q : ir.program.Program) (P : Program) : Prop where
  rep : ProgramRep q P
  defs : ∀ D ∈ P.definitions, DefinitionBounds D
  measures : ∀ m ∈ P.measures, m.Named ∧ m.Counted
  nodes : ∀ i < q.exprs.nodes.val.length, ∃ e, ExprRep q.exprs.nodes.val i e ∧ e.Named ∧ e.Counted

variable {M : Type} {host : eval.storage.Storage M} {start mid last finish : M}
  {p q : ir.program.Program} {a : ir.annotations.Annotations} {sizes : alloc.vec.Vec U64}

theorem decode_program (law : KeepsCells host) {count : Usize}
    (checked : DeclarationChecks host start mid p)
    (fields : q = {p with exprs := q.exprs})
    (idx : Indexed q.exprs.nodes.val q.exprs.slots.val sizes.val q.exprs.nodes.val.length)
    (ev : plan.admission.evidence.evidence host last q a (alloc.vec.Vec.deref sizes) =
      ok (.Ok none,finish))
    (room : plan.room.count_items q a = ok (.Ok count)) : ∃ P, Decoded q P := by
  obtain ⟨counts,initial,final,scan⟩ := scanned law (fun _ => False) (fun _ => False) ev
  have refs := (program_references (a := a) scan.visited scan.valid).2
  simp only [deref_val,idx.len] at refs
  obtain ⟨_,k,w,maximum,bound,below⟩ := raw_bounds room
  have nodes := indexed_decodes idx below
  have available : ∀ i < q.exprs.nodes.val.length, Decodable q.exprs.nodes.val i := by
    intro i hi
    obtain ⟨e,rep,_⟩ := nodes i hi
    exact ⟨e,rep⟩
  have widths := (definitions_fit (ds := alloc.vec.Vec.deref q.definitions) (k := 2#usize)
    (b := 0#usize) 0#usize maximum (by omega)).2
  have ds : q.definitions = p.definitions := by have h := congrArg ir.program.Program.definitions fields; exact h
  have ms : q.measures = p.measures := by have h := congrArg ir.program.Program.measures fields; exact h
  have root : q.root = p.root := by have h := congrArg ir.program.Program.root fields; exact h
  simp [deref_val,ds] at widths
  simp [ds] at refs
  obtain ⟨defs,defRep,defBounds⟩ := decode_list (xs := p.definitions.val)
    (DefRep q.exprs.nodes.val) DefinitionBounds
    (fun d hd => decode_definition available (checked.fields d hd) (widths d hd) (refs d hd))
  obtain ⟨meas,mRep,mBounds⟩ := decode_list (xs := p.measures.val) MeasureDeclRep
    (fun m => m.Named ∧ m.Counted) (fun m hm => decode_measure_decl (checked.factors m hm))
  exact ⟨⟨defs,meas,p.root.val⟩,⟨⟨ds.symm ▸ defRep,ms.symm ▸ mRep,congrArg _ root,checked.root⟩,
    defBounds,mBounds,nodes⟩⟩

end Lemma.Link.Admission
