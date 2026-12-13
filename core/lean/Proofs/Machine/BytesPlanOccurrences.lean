module
public import Proofs.Machine.BytesHeapPut
public import Proofs.Plan.OccApps
public import Proofs.Plan.ReportsBounds
public import Proofs.Plan.AcyclicMain

/-! Entry planning builds fresh vectors. Occurrences count positions, even
when distinct positions name the same node. The walk retains stale slots. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Ir Lemma.Proofs
open Lemma.plan.occurrences

namespace Lemma.Machine

theorem History.mapWork {S T : Type} {body : S → Result (ControlFlow S T)}
    {p q : S → ControlFlow S T → Prop} {s t} (hist : History body p s t)
    (imp : ∀ z r, p z r → q z r) : History body q s t := by
  induction hist with
  | stop call h => exact .stop call (imp _ _ h)
  | more call h tail ih => exact .more call (imp _ _ h) ih

end Lemma.Machine

namespace Lemma.Machine.GlobalBytes

theorem planPrefixes {n width} (le : n ≤ nameLimit) (size : width ≤ 48) : PushRoom n width :=
  pushRoom (keyed_vec_fits (le.trans (by decide)) (size.trans (by decide))) (size.trans (by decide))

/-- Each arm returns the builder itself. This includes the initial default
of choose, both positions per branch, and the head before the lookup keys. -/
def PartBuffers (rp : ir.program.Program) (ra : ir.annotations.Annotations) (o : Occurrence) :=
  ∃ n parts kids, rp.exprs.nodes.val[o.expr.val]? = some n ∧
    node_parts n = ok parts ∧ ids parts = nodeParts n ∧
    PushRoom parts.val.length idBytes ∧ children rp ra o = ok kids ∧
    kids.val.length ≤ parts.val.length ∧ PushRoom kids.val.length 48

theorem partBuffers {rp ra P A o x} (hin : PlanInputs rp ra P A)
    (rep : OccurrenceRep rp ra o x) (has : P.HasExpr x.1) : PartBuffers rp ra o := by
  obtain ⟨node, pos⟩ := occ_exprrep_node rep.1
  have fits := hasExpr_parts_le hin.2.2.2.2.1 has
  have eq := (ExprRep.parts_rep rep.1 pos).length_eq
  obtain ⟨parts, call, idsEq⟩ := node_parts_ids node (eq.trans_le fits)
  have len : parts.val.length = x.1.parts.length := (forall₂_ids_parts idsEq
    (ExprRep.parts_rep rep.1 pos)).length_eq
  obtain ⟨kids, run, rel⟩ := children_spec hin o x.1 x.2.2.2 rep.1 rep.2.2.2 fits x.2.1 rep.2.1
  have small : parts.val.length ≤ nameLimit := by
    rw [len]
    exact (hin.2.2.2.2.1.2.2.1.2.2.2.2.2.2.1 x.1 has).1.le
  have sub : kids.val.length ≤ parts.val.length := by
    rw [len, rel.length_eq]
    exact kidsOf_length_le ..
  exact ⟨node, parts, kids, pos, call, idsEq, planPrefixes small (by decide), run, sub,
    planPrefixes (sub.trans small) (by decide)⟩

def RootBuffers (rp : ir.program.Program) (ra : ir.annotations.Annotations) (r : plan.occurrences.Root) :=
  ∃ out stack, occurrences rp ra 0#u128 r.expr r.ann = ok out ∧
    (alloc.vec.Vec.new Occurrence).push ⟨r.expr,0#u128,false,r.ann⟩ = ok stack ∧
    PushRoom out.val.length 48 ∧
    History (occBody rp ra) (fun q _ => q.2.2.val ≤ q.2.1.val.length ∧
      q.2.1.val.length ≤ out.val.length ∧ PushRoom q.2.1.val.length 48)
      (alloc.vec.Vec.new _,stack,1#usize) out ∧
    ∀ o ∈ out.val, PartBuffers rp ra o

theorem rootBuffers {rp ra P A r x} (hin : PlanInputs rp ra P A)
    (rep : RootEntryRep rp ra r x) (has : P.HasExpr x.2.1) : RootBuffers rp ra r := by
  obtain ⟨out, call, rel, stack, init, hist⟩ :=
    occurrences_history hin has (frames := 0#u128) (F := 0) (by simp) rep.1 rep.2
  have small : out.val.length ≤ nameLimit := by
    rw [rel.length_eq]
    exact (occ_length_le ..).trans (AnnRefRep.size_lt hin.2.2.2.1 rep.2).le
  have room := planPrefixes (width := 48) small le_rfl
  refine ⟨out,stack,call,init,room,?_,?_⟩
  · have state : ∀ q, OccPending rp ra (Expr.occ 0 x.2.2 x.2.1) q →
        q.2.2.val ≤ q.2.1.val.length ∧ q.2.1.val.length ≤ out.val.length ∧
          PushRoom q.2.1.val.length 48 := by
      rintro q ⟨a,b,ha,hb,rest,top,allocated⟩
      rw [← rel.length_eq] at allocated
      exact ⟨top,allocated,fun k le => room k (le.trans allocated)⟩
    exact hist.mapWork (fun q _ h => state q h)
  · intro o mem
    obtain ⟨it,hit,hrep⟩ := ac_forall₂_mem_left rel mem
    exact partBuffers hin hrep (hasExpr_of_sub has (occ_sub _ _ _ it hit))

/-- The member prefix and all table rows grow the same root vector.
Every annotation contributes at least one node, including a default. -/
def DefinitionBuffers (rp : ir.program.Program) (ra : ir.annotations.Annotations) (d : Usize)
    (out : alloc.vec.Vec Occurrence) :=
  definition_occurrences rp ra d 0#u128 = ok out ∧ PushRoom out.val.length 48 ∧
  ∃ roots, roots_of rp ra d = ok roots ∧ PushRoom roots.val.length 40 ∧
    ∀ r ∈ roots.val, RootBuffers rp ra r

theorem definitionBuffers {rp ra P A D} {d : Usize} (hin : PlanInputs rp ra P A)
    (hd : P.definitions[d.val]? = some D) :
    ∃ out, DefinitionBuffers rp ra d out ∧
      List.Forall₂ (OccurrenceRep rp ra) out.val (D.occs A d.val 0) := by
  have idx : NatRep d d.val := ⟨rfl, (List.getElem?_eq_some_iff.mp hd).1.trans
    hin.2.2.2.2.1.2.2.1.1⟩
  obtain ⟨out,call,rel⟩ := Produce.definitionOccurrences_proof rp ra P A d 0#u128 0 d.val D
    hin idx hd (by simp)
  obtain ⟨roots,run,rep⟩ := spec_ex (roots_of_spec rp ra P A hin d d.val D idx hd)
  have total := (rootsOf_size_le_spot (A := A) hd).trans hin.2.2.2.2.2.2.1.le
  have small : out.val.length ≤ nameLimit := rel.length_eq.trans_le
    ((defOccs_length_le A d.val D 0).trans total)
  have count : roots.val.length ≤ nameLimit := by
    rw [rep.length_eq]
    apply le_trans _ total
    have bound := List.length_le_sum_of_one_le ((D.rootsOf A d.val).map fun x => x.2.2.size)
      (by intro n hn; obtain ⟨x, -, rfl⟩ := List.mem_map.mp hn; exact ann_size_pos _)
    simpa using bound
  refine ⟨out,⟨call,planPrefixes small le_rfl,roots,run,planPrefixes count (by decide),?_⟩,rel⟩
  intro r mem
  obtain ⟨x,hx,hr⟩ := ac_forall₂_mem_left rep mem
  exact rootBuffers hin hr (rootsOf_hasExpr hd x hx)

end Lemma.Machine.GlobalBytes
