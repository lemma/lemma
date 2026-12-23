module

public import Proofs.Query.JunctionFlags
public import Proofs.Query.RuleTry

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldMono (repRep_mono)
open Lemma.Link.WorldEnsure (from_halt)

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem junction_paid_step (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs)
    {reps : Slice eval.query.table.Rep} {sc : List Place} {R : Place → ARec}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val (sc.map fun ρ => (R ρ).rep))
    {w : Late.World} (he : ∀ ρ ∈ sc, Late.ARec.Rep w ρ (R ρ))
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    {k m : Usize} (hk : k.val < m.val) (hm : m.val ≤ sc.length) (hl : sc.length ≤ πs.length)
    (room : rs.length + πs.length + 2 ≤ Usize.max)
    (hg : GatheredRep nodes heap g A (readsAdd rs (πs.take k.val)) any)
    {b hit every values violation present : Bool}
    (flags : JunctionFlags w b R sc πs.length m.val k.val hit every values violation present) :
    ∃ p π g' k' h e v f t, ps.val[k.val]? = some p ∧ PlaceRep nodes heap p π ∧
      Lemma.Link.QueryLists.directRead g p = ok g' ∧
      (∀ {M : Type} (op : eval.cells.OperandBuffer M) (ids : eval.table.IndexBuffer M)
        (slots : plan.typing.Slot M eval.outcome.Place) (s u : M),
        eval.query.astep.Gathered.try_read ids slots g p s = ok (.Ok (),g',u) →
        eval.query.astep.lists.junction_results_loop.body op ids slots
          heap ps reps m b g s k hit every values violation present =
          ok (cont (g', u, k', h, e, v, f, t))) ∧
      k'.val = k.val + 1 ∧ GatheredRep nodes heap g' A (readsAdd rs (πs.take k'.val)) any ∧
      JunctionFlags w b R sc πs.length m.val k'.val h e v f t := by
  obtain ⟨π,hπ⟩ : ∃ π, πs[k.val]? = some π := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ρ,hρ⟩ : ∃ ρ, sc[k.val]? = some ρ := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have ha : (sc.map fun x => (R x).rep)[k.val]? = some (R ρ).rep := by
    rw [List.getElem?_map,hρ]; rfl
  obtain ⟨p,hpp,hpr⟩ := Lemma.Link.forall₂_getElem?' hp hπ
  obtain ⟨r,hrr,hrA⟩ := Lemma.Link.forall₂_getElem?' hr ha
  have len := length_readsAdd rs (πs.take k.val)
  simp only [List.length_take] at len
  obtain ⟨g1,read,hg1,-⟩ := spec_imp_exists (gathered_read_spec hn hw hg hpr (by omega))
  obtain ⟨k1,inc,ki⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
  have succ : k1.val = k.val + 1 := by simpa using ki
  have take : πs.take (k.val + 1) = πs.take k.val ++ [π] := by rw [List.take_add_one,hπ]; rfl
  refine ⟨p,π,g1,k1,hit || (R ρ).rep.mayBool b,every && (R ρ).rep.mayNot b,
    values && otherValue b (R ρ).rep,violation || (R ρ).rep.mayViolation,
    present || (R ρ).rep.isTop,hpp,hpr,read,?_,succ,?_,?_⟩
  case refine_3 =>
    rw [succ]
    exact flags.next hρ (he ρ (List.mem_of_getElem? hρ))
  case refine_2 =>
    rw [succ,take,readsAdd_append]
    exact hg1
  intro M op ids slots s u charge
  obtain ⟨_,mb,rfl⟩ := spec_imp_exists (may_bool_spec hrA b)
  obtain ⟨_,mn,rfl⟩ := spec_imp_exists (may_not_spec hrA b)
  obtain ⟨_,mv,rfl⟩ := spec_imp_exists (may_violation_spec hrA)
  obtain ⟨_,mo,rfl⟩ := spec_imp_exists (may_other_value_spec hrA b)
  obtain ⟨t,mt,ht⟩ := spec_imp_exists (rep_is_top_spec hrA)
  have te : (R ρ).rep.isTop = t := by
    cases t
    · generalize (R ρ).rep = a at *
      cases a <;> simp_all [ARep.isTop]
    · obtain ⟨P,hP⟩ := ht.1 rfl
      rw [hP]; rfl
  have hlt : ¬ k ≥ m := Nat.not_le.mpr hk
  unfold eval.query.astep.lists.junction_results_loop.body
  simp only [hlt, ↓reduceIte, Lemma.Link.typ_slice_index _ _ _ hpp, bind_ok,
    charge,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    Lemma.Link.typ_slice_index _ _ _ hrr,mb,mn,mv,mo,mt,inc,te]
  have choice (a b : Bool) : (if a then ok true else ok b) = ok (a || b) := by cases a <;> rfl
  have both (a b : Bool) : (if a then ok b else ok false) = ok (a && b) := by cases a <;> rfl
  simp only [choice, both, bind_ok]

theorem junction_scan_step (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs)
    {reps : Slice eval.query.table.Rep} {sc : List Place} {R : Place → ARec}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val (sc.map fun ρ => (R ρ).rep))
    {w : Late.World} (he : ∀ ρ ∈ sc, Late.ARec.Rep w ρ (R ρ))
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    {k m : Usize} (hk : k.val < m.val) (hm : m.val ≤ sc.length) (hl : sc.length ≤ πs.length)
    (room : rs.length + πs.length + 2 ≤ Usize.max)
    (hg : GatheredRep nodes heap g A (readsAdd rs (πs.take k.val)) any)
    {b hit every values violation present : Bool}
    (flags : JunctionFlags w b R sc πs.length m.val k.val hit every values violation present)
    (op : eval.cells.OperandBuffer Unit) :
    ∃ g' k' h e v f t,
      eval.query.astep.lists.junction_results_loop.body op directIds
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
        heap ps reps m b g () k hit every values violation present =
          ok (cont (g', (), k', h, e, v, f, t)) ∧
      k'.val = k.val + 1 ∧ GatheredRep nodes heap g' A (readsAdd rs (πs.take k'.val)) any ∧
      JunctionFlags w b R sc πs.length m.val k'.val h e v f t := by
  obtain ⟨p,π,g1,k1,h,e,v,f,t,-,-,read,replay,inc,rep,step⟩ :=
    junction_paid_step hn hw hp hr he hk hm hl room hg flags
  refine ⟨g1,k1,h,e,v,f,t,replay _ _ _ _ _ ?_,inc,rep,step⟩
  simp only [direct_read,read,bind_ok]

end Lemma.Link.QueryLists
