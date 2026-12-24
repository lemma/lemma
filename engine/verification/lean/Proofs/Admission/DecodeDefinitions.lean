module
public import Proofs.Admission.DeclarationEntry
public import Proofs.Admission.References
public import Proofs.Admission.DecodeNode
public import Proofs.Admission.NodeParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

theorem decode_list {α β : Type} {xs : List α} (rep : α → β → Prop) (good : β → Prop)
    (build : ∀ x ∈ xs, ∃ y, rep x y ∧ good y) :
    ∃ ys, List.Forall₂ rep xs ys ∧ ∀ y ∈ ys, good y := by
  induction xs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,rel,ok⟩ := build x (by simp)
    obtain ⟨ys,rels,all⟩ := ih (fun z hz => build z (by simp [hz]))
    exact ⟨y::ys,.cons rel rels,List.forall_mem_cons.mpr ⟨ok,all⟩⟩

variable {ns : List ir.program.Node}

def TableBounds (t : Table) : Prop :=
  t.measure < nameLimit ∧ t.rows.length < nameLimit ∧ ∀ r ∈ t.rows, r.name < nameLimit

theorem decode_table (nodes : ∀ i < ns.length, Decodable ns i)
    {t : ir.program.Table} (fields : TableFields t)
    (refs : ∀ r ∈ t.rows.val, r.size.val < ns.length) :
    ∃ table, TableRep ns t table ∧ TableBounds table := by
  have build : ∀ r ∈ t.rows.val, ∃ y, UnitRowRep ns r y ∧ y.name < nameLimit := by
    intro r mem
    obtain ⟨e,expr⟩ := nodes _ (refs r mem)
    have nm := fields.2.2 _ mem
    exact ⟨⟨r.name.val,e⟩,⟨⟨rfl,nm⟩,expr⟩,nm⟩
  obtain ⟨rows,rs,all⟩ := decode_list (UnitRowRep ns) (fun r => r.name < nameLimit) build
  exact ⟨⟨t.measure.val,rows⟩,⟨⟨rfl,fields.1⟩,rs⟩,fields.1,rs.length_eq ▸ fields.2.1,all⟩

def DefinitionBounds (d : Definition) : Prop :=
  d.members.length < nameLimit ∧ d.key.length < nameLimit ∧
  (∀ m ∈ d.members, MemberBounds m) ∧ (∀ l ∈ d.key, l < nameLimit) ∧
  ∀ t ∈ d.tables, TableBounds t

theorem decode_definition (nodes : ∀ i < ns.length, Decodable ns i)
    {d : ir.program.Definition} (fields : DefinitionFields d)
    (width : ∀ m ∈ d.members.val, MemberFits m) (refs : References ns.length d) :
    ∃ D, DefRep ns d D ∧ DefinitionBounds D := by
  obtain ⟨ml,kl,keys,members⟩ := member_checks fields.1
  obtain ⟨ms,rep,all⟩ := decode_list (xs := d.members.val) (MemberRep ns) MemberBounds
    (fun m h => decode_member (members m h) (width m h) (nodes _ (refs.1 m h)))
  obtain ⟨ts,tables,good⟩ := decode_list (xs := d.tables.val) (TableRep ns) TableBounds
    (fun t h => decode_table nodes (fields.2 t h) (refs.2 t h))
  have key := map_rep (xs := d.key.val) (R := NatRep) (·.val) (fun x h => ⟨rfl,keys x h⟩)
  refine ⟨⟨ms,_,ts⟩,⟨rep,key,tables⟩,rep.length_eq ▸ ml,key.length_eq ▸ kl,all,?_,good⟩
  intro l hl
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  exact keys x hx

end Lemma.Link.Admission
