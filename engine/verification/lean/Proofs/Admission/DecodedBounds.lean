module
public import Proofs.Plan.ReportsSizes
public import Proofs.Admission.DecodeProgram

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

variable {M : Type} {host : eval.storage.Storage M} {start mid : M}
  {p q : ir.program.Program} {P : Program}

theorem Decoded.expression (d : Decoded q P) (wf : WfProgram q)
    (e : Expr) (mem : P.HasExpr e) : e.Named ∧ e.Counted := by
  rcases stored_or_unit d.rep _ mem with ⟨i,rep⟩ | ⟨⟨k,m,u⟩,hs,rfl⟩
  · obtain ⟨x,rx,n,c⟩ := d.nodes _ rep.lt
    cases PremRep_functional wf.1.1 i x e rx rep
    exact ⟨n,c⟩
  · obtain ⟨D,t,r,atD,ht,hr,rfl,rfl⟩ := Encode.mem_sizeSpots.mp hs
    have tab := (d.defs D (List.mem_of_getElem? atD)).2.2.2.2 t ht
    exact ⟨⟨tab.1,tab.2.2 r hr⟩,by simp [Expr.parts]; decide,trivial⟩

theorem Decoded.named (d : Decoded q P) (wf : WfProgram q) : P.Named := by
  refine ⟨d.rep.2.2.2,fun m h => (d.measures m h).1,?_,fun e h => (d.expression wf e h).1⟩
  intro D hD
  obtain ⟨_,_,members,keys,tables⟩ := d.defs D hD
  exact ⟨fun m h => (members m h).1,keys,fun t ht => ⟨(tables t ht).1,(tables t ht).2.2⟩⟩

theorem Decoded.counted (d : Decoded q P) (wf : WfProgram q)
    (checked : DeclarationChecks host start mid p)
    (fields : q = {p with exprs := q.exprs})
    (expressions : ∃ es : List Expr, (∀ e, P.HasExpr e → e ∈ es) ∧ es.length < nameLimit) :
    P.Counted := by
  have ds := congrArg ir.program.Program.definitions fields
  have ms := congrArg ir.program.Program.measures fields
  change q.definitions = p.definitions at ds
  change q.measures = p.measures at ms
  obtain ⟨tabs,rows⟩ := definition_totals d.rep.1
  rw [ds] at tabs rows
  have tables := tabs ▸ checked.tables
  refine ⟨?_,?_,fun m h => (d.measures m h).2,?_,rows ▸ checked.rows,tables,
    fun e h => (d.expression wf e h).2,expressions⟩
  · rw [← d.rep.1.length_eq,ds]; exact checked.definitions
  · rw [← d.rep.2.1.length_eq,ms]; exact checked.measures
  · intro D hD
    obtain ⟨m,k,members,_,all⟩ := d.defs D hD
    have le := le_sum_of_mem' P.definitions (fun x => x.tables.length) hD
    exact ⟨m,k,lt_of_le_of_lt le tables,fun x h => (members x h).2,
      fun t h => (all t h).2.1⟩

def ExpressionAllowance (P : Program) :=
  ∃ es : List Expr, (∀ e, P.HasExpr e → e ∈ es) ∧ es.length < nameLimit

theorem Decoded.allowance (d : Decoded q P) (wf : WfProgram q)
    (units : List Expr)
    (cover : ∀ s ∈ Encode.sizeSpots P, Expr.sizeOf s.2.1 s.2.2 ∈ units)
    (small : q.exprs.nodes.val.length + units.length < nameLimit) : ExpressionAllowance P := by
  obtain ⟨es,rel,_⟩ := decode_list (xs := List.range q.exprs.nodes.val.length)
    (ExprRep q.exprs.nodes.val) (fun e => e.Named ∧ e.Counted)
    (fun i h => d.nodes i (List.mem_range.mp h))
  refine ⟨es ++ units,?_,by rw [List.length_append,← rel.length_eq,List.length_range]; exact small⟩
  intro e he
  rw [List.mem_append]
  rcases stored_or_unit d.rep _ he with ⟨i,rep⟩ | ⟨s,hs,rfl⟩
  · have get : (List.range q.exprs.nodes.val.length)[i]? = some i :=
      List.getElem?_eq_some_iff.mpr ⟨by simpa using rep.lt,by simp⟩
    obtain ⟨x,hx,rx⟩ := forall₂_getElem? rel get
    cases PremRep_functional wf.1.1 i x e rx rep
    exact .inl (List.mem_of_getElem? hx)
  · exact .inr (cover _ hs)

theorem Decoded.row_allowance (d : Decoded q P) (wf : WfProgram q)
    (fields : q = {p with exprs := q.exprs}) (same : q.exprs.nodes = p.exprs.nodes)
    (room : p.exprs.nodes.val.length + (p.definitions.val.map rowCount).sum < nameLimit) :
    ExpressionAllowance P := by
  have ds := congrArg ir.program.Program.definitions fields
  change q.definitions = p.definitions at ds
  apply d.allowance wf ((Encode.sizeSpots P).map fun s => Expr.sizeOf s.2.1 s.2.2)
  · exact fun s hs => List.mem_map.mpr ⟨s,hs,rfl⟩
  · rw [List.length_map,Encode.sizeSpots_length,Program.rowCount,← (definition_totals d.rep.1).2,
      same,ds]
    exact room

end Lemma.Link.Admission
