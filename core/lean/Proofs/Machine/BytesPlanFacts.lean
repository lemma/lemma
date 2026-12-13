module
public import Proofs.Machine.BytesPlanScope

/-! The applications, their argument labels and the open matrix built
before the fixed point. Changes to a flag preserve the row length. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Ir Lemma.Proofs
open Lemma.plan.occurrences

namespace Lemma.Machine.GlobalBytes

theorem applicationArity {P : Program} {A : Annotations} (rep : P.Representable)
    {x : Nat × Nat × List (Nat × Expr) × Bool × Ann} (mem : x ∈ P.applications A) :
    x.2.2.1.length ≤ nameLimit := by
  obtain ⟨⟨D,d⟩,hd,hx⟩ := List.mem_flatMap.mp mem
  obtain ⟨o,ho,eq⟩ := List.mem_filterMap.mp hx
  have has := occs_hasExpr P A d D 0 (List.mem_zipIdx_iff_getElem?.mp hd) o ho
  have size := (rep.2.2.1.2.2.2.2.2.2.1 o.1 has).1.le
  cases h : o.1 with
  | apply f n args =>
    rw [h] at eq size
    cases eq
    simpa [Expr.parts] using size
  | _ => rw [h] at eq; cases eq

def LabelBuffers (rp : ir.program.Program) (a : Application) (labels : alloc.vec.Vec Usize) :=
  ∃ f n args, rp.exprs.nodes.val[a.expr.val]? = some (.Apply f n args) ∧
    labels_of_arguments args.deref = ok labels ∧ argument_labels rp a = ok labels ∧
    PushRoom labels.val.length idBytes

theorem labelBuffers {rp ra P A} (hin : PlanInputs rp ra P A) {apps labels k}
    (rep : List.Forall₂ (ApplicationRep rp ra) apps (P.applications A))
    (atK : PremLabelsAt rp apps labels k) (a : Application) (pos : apps[k]? = some a) :
    ∃ row, labels[k]? = some row ∧ LabelBuffers rp a row := by
  obtain ⟨x,hx,ar⟩ := ac_forall₂_mem_left rep (List.mem_of_getElem? pos)
  obtain ⟨f,n,args,node,row,slot,values⟩ := atK a pos
  obtain ⟨g,m,actual,idx,rel,-⟩ := PremApp_node ar
  rw [node] at idx
  cases idx
  have length := rel.parts.length_eq
  simp only [List.length_map] at length
  have le : row.val.length ≤ nameLimit := by
    rw [values,List.length_map,length]
    exact applicationArity hin.2.2.2.2.1 hx
  obtain ⟨out,run,hout⟩ := spec_ex (PremArgumentLabels_spec rp a f n args node)
  have heq : out = row := alloc.vec.Vec.ext _ _ (hout.trans values.symm)
  subst out
  obtain ⟨v,call,hv⟩ := spec_ex (PremLabelsOfArguments_spec args.deref)
  have veq : v = row := alloc.vec.Vec.ext _ _ (by simpa [values] using hv)
  exact ⟨row,slot,f,n,args,node,veq ▸ call,run,planPrefixes le (by decide)⟩

def FlagBuffers (rp : ir.program.Program) (flags : alloc.vec.Vec (alloc.vec.Vec Bool)) :=
  PushRoom flags.val.length chunkBytes ∧
  ∀ (d : Nat) (rd : ir.program.Definition), rp.definitions.val[d]? = some rd →
    ∃ row : alloc.vec.Vec Bool, flags.val[d]? = some row ∧ row.val.length = rd.members.val.length ∧
      PushRoom row.val.length 1

theorem flagBuffers {rp ra P A} {flags : alloc.vec.Vec (alloc.vec.Vec Bool)} (hin : PlanInputs rp ra P A)
    (shape : PremShape rp flags.val) : FlagBuffers rp flags := by
  have counted := hin.2.2.2.2.1.2.2.1
  refine ⟨planPrefixes (shape.1.trans_le (hin.1.1.length_eq.trans_le counted.1.le)) (by decide),?_⟩
  intro d rd hd
  obtain ⟨D,pos,rep⟩ := PremForall₂_getElem?' hin.1.1 d rd hd
  obtain ⟨row,hrow,len⟩ := shape.2 d rd hd
  have small := (counted.2.2.2.1 D (List.mem_of_getElem? pos)).1
  exact ⟨row,hrow,len,planPrefixes (len.trans_le (rep.1.length_eq.trans_le small.le)) (by decide)⟩

def FactBuffers (rp : ir.program.Program) (ra : ir.annotations.Annotations) (F : plan.premises.Facts) :=
  plan.premises.Facts.new rp ra = ok F ∧ applications rp ra = ok F.applications ∧
  PushRoom F.applications.val.length 48 ∧ PushRoom F.labels.val.length chunkBytes ∧
  (∀ (k : Nat) (a : Application), F.applications.val[k]? = some a →
    ∃ row, F.labels.val[k]? = some row ∧ LabelBuffers rp a row) ∧
  FlagBuffers rp F.open ∧ ScopeBuffers rp F.applications.deref F.sealed.val

theorem factBuffers {rp ra P A F} (hin : PlanInputs rp ra P A)
    (call : plan.premises.Facts.new rp ra = ok F) : FactBuffers rp ra F := by
  obtain ⟨apps,run,rep⟩ := Produce.applications_proof rp ra P A hin
  have cost := scopeBuffers hin apps.deref (by simpa using rep)
  obtain ⟨f,hf,eq,len,labels,shape,-,-,-,scope⟩ := spec_ex
    (PremFactsNew_core rp ra (PremWf_of_rep hin.1) apps run (PremAppsOk_of_rep rep)
      (PremGv rp) (fun _ _ _ _ _ h _ => h) (fun _ _ _ _ _ _ h => h)
      (ScopeBuffers rp apps.deref) cost)
  rw [call] at hf
  cases Result.ok_injective hf
  subst apps
  have small := rep.length_eq.trans_le ((apps_total_le P A).trans hin.2.2.2.2.2.2.1.le)
  exact ⟨call,run,planPrefixes small le_rfl,planPrefixes (len.trans_le small) (by decide),
    fun k => labelBuffers hin rep (labels k),flagBuffers hin shape,scope⟩

end Lemma.Machine.GlobalBytes
