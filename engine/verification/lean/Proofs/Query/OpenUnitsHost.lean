module
public import Proofs.Query.GraphGivensLoop
public import Proofs.Query.GraphWrites
public import Proofs.Query.SpanUnits

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval RoomUnit Meas QueryHnf query.graph QueryGraph QueryWorld TableSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry pat edge : Usize} {bound : Nat}

/-- The checked unit computation for any member at any point in this traversal. -/
def UnitDiscovery (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (ctx : context.Ctx) (P : Program) : Prop :=
  ∀ {state prior} {d l : Usize}, live state prior → Passed m prior →
    (∃ D mm, P.definitions[d.val]? = some D ∧ D.member l.val = some mm) →
    try_nameable_units (UnitBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      ctx d l state ⦃ r => WorldEnded m live prior id
        (try_nameable_units Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _)
          ctx d l ()) (r.1,(),r.2) ⦄

    variable {layout : InferenceLayout} {header siteEdge stride integer : Usize}

open Hnf QueryWorld Lemma.Size

theorem CandidateHost.unit_discovery (b : CandidateHost host m live word entry stride bound)
    (sites : SiteHost host m live word entry header siteEdge)
    (physical : ObservedHost host m live layout) (native : layout.Native)
    (terms : FreshHost (Usize × plan.measures.Wide) host m live layout.term)
    (axes : ColumnHost host m live word measureLimit)
    (headers : FreshHost (alloc.vec.Vec eval.query.hnf.Integer) host m live layout.row)
    (coeff : FreshHost eval.query.hnf.Integer host m live integer) (size : integer.val ≤ 48)
    (limbs : FreshHost U32 host m live 4#usize)
    {pivot : Usize} (pivots : FreshHost eval.query.hnf.Pivot host m live pivot)
    (pivotSize : pivot.val ≤ 48)
    {ctx : context.Ctx} {P : Program} {A : Annotations} (env : VEnv ctx P A)
    (ann : Annotations.Fits P A) (shape : Shaped P A)
    (space : defRowsFrom ctx.program.definitions.val 0 ≤ bound) (work : P.unitWork A ≤ stepRoom) :
    UnitDiscovery host m live ctx P := by
  intro state prior d l here paid hm
  exact b.nameable_units sites physical native terms axes headers coeff size limbs pivots
    pivotSize here paid env ann shape hm space work

/-- Only the first consultation of a declaration computes its unit targets.
The index entry is paid for even when the subsequent computation stops. -/
theorem GraphHost.open_units (b : GraphHost host m live word entry pat edge bound)
    {ctx : context.Ctx} {c : Ctx} (V : RoomUnit.VEnv ctx c.prog c.ann)
    (units : UnitDiscovery host m live ctx c.prog)
    (g : query.machine.GivenAt)
    (hm : ∃ D mm, c.prog.definitions[g.definition.val]? = some D ∧ D.member g.label.val = some mm)
    (met : Consulted) (wf : WfKeyTable met.members)
    (few : met.members.entries.val.length < bound)
    {T : Nat → Prop} (targets : TargetsRep c met.targets T)
    (here : live state prior) (paid : Passed m prior) :
    try_open_units (table.IndexBuffer.Blanket host) (UnitBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket _ host) ctx g met state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,_) ← try_open_units Lemma_irEvalTableIndexBuffer
              Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _) ctx g met ()
            ok (a,t)) r ⦄ := by
  obtain ⟨⟨added,t⟩,ins,-⟩ := spec_imp_exists
    (insert_spec met.members (g.definition,g.label,0#usize) 0#usize wf
      (fun _ => by have := b.room; omega))
  obtain ⟨xs,bill,mid,marked⟩ := b.merge.mark b.width here paid few ins
  have cx := bill.layout b.cells b.start
  unfold try_open_units
  rcases marked with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp only [table.IndexBuffer.Blanket.remember,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped paid cx stop rfl
  simp only [table.IndexBuffer.Blanket.remember,call,Lemma_irEvalTableIndexBuffer.remember,
    ins,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases added
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted cx active pass rfl
  simp only [ite_true]
  refine WorldEnded.after_writes cx paid ?_
  refine spec_bind (units active pass hm) ?_
  rintro ⟨r,next⟩ ⟨ys,ay,result⟩
  dsimp only at result ⊢
  rcases result with ⟨alive,passing,direct⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped pass ay stop rfl
  have sem := try_nameable_units_spec V g.definition g.label hm
  rw [direct,spec_ok] at sem
  simp only [direct,uncurry,bind_ok]
  cases r with
  | Err reason =>
    simp only [WorldId.from_err,bind_ok,uncurry,spec_ok]
    exact .granted ay alive passing rfl
  | Ok u =>
    have hU : ∀ x ∈ (alloc.vec.Vec.deref u).val, x.1.val < met.targets.val.length := by
      rw [Lemma.Proofs.deref_val, targets.1]
      exact units_def_lt sem
    obtain ⟨v,mark,-⟩ := spec_imp_exists
      (mark_units_spec met.targets.slice (alloc.vec.Vec.deref u) T hU targets.2)
    simp only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,mark,spec_ok]
    exact .granted ay alive passing rfl

end Lemma.Ir.Execution
