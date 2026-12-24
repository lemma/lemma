module
public import Proofs.Admission.Lookup

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir

namespace Lemma.Link.Admission
open HeapSpec plan.admission.evidence

abbrev Ledger (a : ir.annotations.Annotations) (P : Program) (u : Uses) :=
  Registered a u (MemberDeclared a P) (UnitDeclared a P)

structure Visited (a : ir.annotations.Annotations) (P : Program) (u v : Uses)
    (cost : Annotations → Nat) : Prop where
  ledger : Ledger a P v
  trees : ∀ A, AnnRep a P A → v.trees.val = min (u.trees.val + cost A) (2^64-1)

variable {a : ir.annotations.Annotations} {P : Program} {u v w : Uses}
  {counts expressions : Slice U64} {d : Usize} {D : Definition}

theorem Visited.then_visit {f g : Annotations → Nat}
    (h : Visited a P u v f) (next : Visited a P v w g) :
    Visited a P u w (fun A => f A + g A) := by
  refine ⟨next.ledger,fun A rep => ?_⟩
  have := h.trees A rep
  have := next.trees A rep
  omega

theorem Ledger.skip (h : Ledger a P u) : Visited a P u u (fun _ => 0) := by
  refine ⟨h,fun _ _ => ?_⟩
  have max : U64.rMax = 2^64 - 1 := by decide
  have bound : u.trees.val ≤ U64.rMax := by scalar_tac
  omega

structure CountTable (a : ir.annotations.Annotations) (counts : Slice U64) : Prop where
  length : counts.val.length = a.nodes.val.length
  earlier : Prefix a.nodes.val counts.val

theorem member_visited (tab : CountTable a counts) (init : Ledger a P u)
    (defAt : P.definitions[d.val]? = some D)
    {m : MemberDecl} (mem : m ∈ D.members)
    {raw : ir.program.Member} (label : raw.label.val = m.label)
    {index : Option Usize} {next : Targets} {b : ir.annotations.Annotations} {valid : Bool}
    (mark : u.members.mark (d,raw.label,0#usize) = ok (index,next))
    (read : readTarget a a.members ir.annotations.MemberAnn.root index {u with members := next}
      counts expressions raw.expr = ok (v,b,valid)) :
    b = a ∧ (valid = true → Visited a P u v (fun A => (A.member d.val m.label).size)) := by
  obtain ⟨rfl,ready⟩ := read_target _ init.members mark _ (member_key_eq d raw.label) read
  refine ⟨rfl,fun good => ?_⟩
  obtain ⟨h,bound⟩ := ready good
  have yes : MemberDeclared b P (d,raw.label,0#usize) :=
    ⟨⟨D,defAt,m,mem,label.symm⟩,fun x hx eq => tab.length ▸ bound x hx eq⟩
  refine ⟨⟨?_,?_,?_⟩,fun A rep => ?_⟩
  · rw [h.members]; exact (init.members.mark yes mark).1
  · rw [h.units]; exact init.units
  · rw [h.ranks]; exact init.ranks
  · have tree := (rep _ D defAt).1 m mem
    unfold memberRoot at tree
    rw [← label] at tree ⊢
    exact h.tree_size tab.earlier tree

theorem unit_visited (tab : CountTable a counts) (init : Ledger a P u)
    (defAt : P.definitions[d.val]? = some D)
    {t : Table} (table : t ∈ D.tables) {r : UnitRow} (mem : r ∈ t.rows)
    {measure : Usize} (hm : measure.val = t.measure)
    {raw : ir.program.UnitRow} (unitName : raw.name.val = r.name)
    {index rank : Option Usize} {next ranks : Targets} {b : ir.annotations.Annotations} {valid : Bool}
    (ranked : u.ranks.mark (d,measure,raw.name) = ok (rank,ranks))
    (mark : u.units.mark (d,measure,raw.name) = ok (index,next))
    (read : readTarget a a.sizes ir.annotations.SizeAnn.root index {u with units := next, ranks}
      counts expressions raw.size = ok (v,b,valid)) :
    b = a ∧ (valid = true → Visited a P u v (fun A => (A.size d.val t.measure r.name).size)) := by
  obtain ⟨rfl,ready⟩ := read_target _ init.units mark _ (unit_key_eq d measure raw.name) read
  refine ⟨rfl,fun good => ?_⟩
  obtain ⟨h,bound⟩ := ready good
  have yes : UnitDeclared b P (d,measure,raw.name) :=
    ⟨⟨D,defAt,t,table,hm.symm,r,mem,unitName.symm⟩,fun x hx eq => tab.length ▸ bound x hx eq⟩
  refine ⟨⟨?_,?_,?_⟩,fun A rep => ?_⟩
  · rw [h.members]; exact init.members
  · rw [h.units]; exact (init.units.mark yes mark).1
  · rw [h.ranks]; exact (init.ranks.mark yes ranked).1
  · have tree := ((rep _ D defAt).2 t table r mem).1
    unfold sizeRoot at tree
    rw [← hm,← unitName] at tree ⊢
    exact h.tree_size tab.earlier tree

end Lemma.Link.Admission
