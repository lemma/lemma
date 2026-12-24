module
public import Proofs.Plan.MeasuresDimDecide
public import Proofs.Admission.UnitAllowance
public import Proofs.Admission.Limbs

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.Admission
open HeapSpec PlanRoom Meas SC.DiscoveryWriter plan.admission.declarations

variable {M : Type} {host : eval.storage.Storage M} {s f : M}
  {p : ir.program.Program} {P : Program}

/-- Each call begins in the host's actual allocation history. No future
request is assumed to succeed. -/
def AdmissionHost (host : eval.storage.Storage M) : Prop :=
  ∀ s : M, ∃ m live layout prior, ObservedHost host m live layout ∧ live s prior ∧ Passed m prior

theorem AdmissionHost.limbs (physical : AdmissionHost host) : LimbHost host := by
  intro state
  obtain ⟨m,live,_,prior,obs,here,paid⟩ := physical state
  exact ⟨m,live,prior,obs.limbs,obs.width,here,paid⟩

theorem dimension_fits {d : Dimension} {v : alloc.vec.Vec (Usize × I64)}
    (rep : DimRep v d) : d.Fits64 := by
  intro i
  rw [rep.2.2 i]
  cases v.val.find? (fun p => p.1.val == i) with
  | none => decide
  | some pair =>
    simp only [Option.map_some,Option.getD_some]
    scalar_tac

theorem narrowed (physical : AdmissionHost host) (rep : ProgramRep p P)
    (room : DimRoom P.measures.length) (len : P.measures.length < nameLimit)
    (valid : ∀ md ∈ P.measures, md.Counted) {i : Usize} {v : alloc.vec.Vec (Usize × I64)}
    (run : plan.measures.try_dim
      (plan.premises.TableBuffer.Blanket (alloc.vec.Vec (Usize × plan.measures.Wide)) host)
      (plan.reports.MeasureBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket (Usize × I64) host) s p i = ok (.Ok (some v),f)) :
    (P.dim i.val).Fits64 := by
  obtain ⟨m,live,layout,prior,obs,here,paid⟩ := physical s
  obtain ⟨o,call,post⟩ := dim_checked_of_measures rep room len valid i
  obtain ⟨_,_,next,⟨actual,_⟩ | ⟨reason,actual,_⟩⟩ := call.execute obs here paid
  · cases ok_injective (actual.symm.trans run)
    exact dimension_fits (v := v) post
  · cases ok_injective (actual.symm.trans run)

theorem dimensions_from {s : M} (physical : AdmissionHost host) (rep : ProgramRep p P)
    (room : DimRoom P.measures.length) (len : P.measures.length < nameLimit)
    (valid : ∀ md ∈ P.measures, md.Counted) (i : Usize)
    (run : dimensions_loop host s p true i = ok (.Ok true,f)) :
    ∀ k, i.val ≤ k → (P.dim k).Fits64 := by
  intro k lo
  by_cases inside : k < P.measures.length
  · have lt : i.val < p.measures.val.length := by rw [rep.2.1.length_eq]; omega
    have more : i < p.measures.len := by scalar_tac
    rw [dimensions_loop,loop] at run
    obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
    simp only [dimensions_loop.body,more,ite_true] at call
    obtain ⟨⟨decision,next⟩,read,after⟩ := (bind_eq_ok ..).mp call
    cases decision with
    | Err =>
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,ok.injEq] at after
      subst step
      cases ok_injective rest
    | Ok value =>
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hj : j.val = i.val + 1 := by simpa using eq
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc,ok.injEq] at after
      subst step
      cases value with
      | none =>
        change dimensions_loop host next p false j = _ at rest
        rw [dimensions_loop,loop] at rest
        simp [dimensions_loop.body,ok.injEq] at rest
      | some v =>
        by_cases hit : k = i.val
        · subst k
          exact narrowed physical rep room len valid read
        exact dimensions_from (s := next) physical rep room len valid j rest k (by omega)
  · rw [Program.dim,Meas.dimFuel_none _ _ _ (List.getElem?_eq_none (by omega))]
    intro m
    simp
termination_by p.measures.val.length - i.val
decreasing_by omega

end Lemma.Link.Admission
