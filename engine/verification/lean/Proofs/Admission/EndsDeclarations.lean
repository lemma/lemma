module
public import Proofs.Admission.EndsUnits
public import Proofs.Admission.DecideCounts
public import Proofs.Admission.DecodeMember

/-! The checks of the declarations return for every program. The answer is a defect that the
artifact has, or the clauses of `Artifact.Valid` about the declarations. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.Admission
open HeapSpec PlanRoom Encode ControlFlow plan.admission.declarations
open plan.admission (Invalid EXPRESSION_LIMIT)

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {s : InferenceLayout} {entry : Usize} {g : Growth}

theorem stored_measure_rep {d : ir.program.MeasureDecl} (named : (storedMeasure d).Named) :
    MeasureDeclRep d (storedMeasure d) := by
  cases d with
  | Own => trivial
  | Derived fs =>
    refine map_rep (R := fun p q => NatRep p.1 q.1 ∧ IntRep p.2 q.2)
      (fun p : Usize × I64 => (p.1.val,p.2.val)) fun p hp => ?_
    have := named _ (List.mem_map_of_mem hp)
    exact ⟨⟨rfl,this.1⟩,⟨rfl,this.2⟩⟩

/-- The dimensions of the measures that are described return: `true` exactly when every one fits. -/
theorem dimensions_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (p : ir.program.Program)
    (a : ir.annotations.Annotations) (named : p.measures.val.length < nameLimit)
    (room : p.measures.val.length ≤ measuresRoom)
    (factors : ∀ d ∈ (artifactOf p a).measures, d.Named ∧ d.Counted) :
    dimensions host state p ⦃ r => EndsAt m live prior r.1 r.2 (fun b => b = true ↔
      ∀ i < (artifactOf p a).measures.length, ((artifactOf p a).dim i).Fits64) ⦄ := by
  have length : (artifactOf p a).measures.length = p.measures.val.length := by simp [artifactOf]
  have rep : ProgramRep (measuresOnly p) (Program.mk [] (artifactOf p a).measures 0) :=
    measures_rep (map_rep _ fun d hd =>
      stored_measure_rep (factors _ (List.mem_map_of_mem hd)).1)
  unfold dimensions dimensions_loop
  refine host_loop (S := M × Bool × Usize) (R := core.result.Result Bool eval.storage.Stop × M) (at_ := (·.1))
    (measure := fun q => p.measures.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ p.measures.val.length ∧
      (q.2.1 = true ↔ ∀ k < q.2.2.val, ((artifactOf p a).dim k).Fits64))
    (answer := (·.1)) (last := (·.2)) (post := fun _ b => b = true ↔
      ∀ i < (artifactOf p a).measures.length, ((artifactOf p a).dim i).Fits64)
    ?_ here paid ⟨by simp,by simp⟩
  rintro ⟨h,valid,i⟩ before alive passed ⟨le,holds⟩
  dsimp only at alive le holds ⊢
  rw [length]
  cases valid with
  | false =>
    have step : dimensions_loop.body host p h false i = ok (done (.Ok false,h)) := by
      simp [dimensions_loop.body]
    simp only [step,spec_ok]
    refine EndsAt.here alive passed ?_
    simp only [Bool.false_eq_true,false_iff] at holds ⊢
    exact fun all => holds fun k hk => all k (by omega)
  | true =>
    by_cases more : i < p.measures.len
    · have lt : i.val < p.measures.val.length := by scalar_tac
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hj : j.val = i.val + 1 := by simpa using eq
      obtain ⟨o,call,post⟩ := Meas.dim_checked_of_measures rep
        (.of_room (by rw [length]; exact named) (by rw [length]; exact room))
        (by show (artifactOf p a).measures.length < _; rw [length]; exact named)
        (fun d hd => (factors d hd).2) i
      obtain ⟨requests,_,next,⟨run,alive',passed'⟩ | ⟨reason,run,stop⟩⟩ :=
        call.execute physical.observed alive passed
      · have step : dimensions_loop.body host p h true i =
            ok (cont (next,core.option.Option.is_some o,j)) := by
          simp only [dimensions_loop.body,ite_true,more]
          rw [show plan.measures.try_dim _ _ _ h p i = ok (.Ok o,next) from run]
          simp only [bind_ok,uncurry,branch_ok,inc]
        simp only [step,spec_ok]
        refine ⟨requests,alive',passed',⟨by omega,?_⟩,by omega⟩
        have here : core.option.Option.is_some o = true ↔ ((artifactOf p a).dim i.val).Fits64 := by
          cases o with
          | some v => exact iff_of_true rfl (dimension_fits post)
          | none => exact iff_of_false Bool.false_ne_true post
        rw [here,hj]
        have prev := holds.mp rfl
        constructor
        · intro fit k hk
          by_cases same : k = i.val
          · subst k; exact fit
          · exact prev k (by omega)
        · exact fun all => all _ (by omega)
      · have step : dimensions_loop.body host p h true i = ok (done (.Err reason,next)) := by
          simp only [dimensions_loop.body,ite_true,more]
          rw [show plan.measures.try_dim _ _ _ h p i = ok (.Err reason,next) from run]
          simp only [bind_ok,uncurry,branch_err,residual_err]
        simp only [step,spec_ok]
        exact ⟨requests,fun _ eq => (by cases eq),
          fun _ eq => (by cases eq; exact growthStop_of_write stop)⟩
    · have step : dimensions_loop.body host p h true i = ok (done (.Ok true,h)) := by
        simp [dimensions_loop.body,more]
      simp only [step,spec_ok]
      refine EndsAt.here alive passed ?_
      rw [show p.measures.val.length = i.val by scalar_tac]
      exact holds

/-- The clauses of `Artifact.Valid` that the declarations have. -/
structure DeclarationsValid (t : Artifact) : Prop where
  program : t.root < nameLimit ∧ t.definitions.length < nameLimit ∧
    t.measures.length < nameLimit ∧ t.nodes.length < nameLimit
  members : ∀ D ∈ t.definitions, D.MembersOk
  tables : ∀ D ∈ t.definitions, ∀ T ∈ D.tables, T.measure < nameLimit ∧ T.rows.length < nameLimit
  units : ∀ D ∈ t.definitions, ∀ T ∈ D.tables, ∀ r ∈ T.rows, r.name < nameLimit
  tableCount : t.tableCount < nameLimit
  rowCount : t.rowCount < nameLimit
  allowance : t.nodes.length + t.distinctUnits < nameLimit
  factors : ∀ m ∈ t.measures, m.Named ∧ m.Counted
  dimensions : ∀ i < t.measures.length, (t.dim i).Fits64

/-- What the answer of a check says: a defect that the artifact has, or `holds`. -/
def Said (t : Artifact) (holds : Prop) : Option Invalid → Prop
  | some reason => (defectOf reason).Holds t
  | none => holds

private theorem measures_part (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (p : ir.program.Program)
    (a : ir.annotations.Annotations) (named : p.measures.val.length < nameLimit)
    (room : p.measures.val.length ≤ measuresRoom) :
    (do
      let b ← measures p
      if b then do
        let (r,next) ← dimensions host state p
        let flow ← core.result.Result.Insts.CoreOpsTry.branch r
        match flow with
        | core.ops.control_flow.ControlFlow.Continue yes =>
          if yes then ok (.Ok none,next) else ok (.Ok (some Invalid.Dimension),next)
        | core.ops.control_flow.ControlFlow.Break err => do
          let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option Invalid) (core.convert.FromSame eval.storage.Stop) err
          ok (stop,next)
      else ok (.Ok (some Invalid.Factors),state) :
        Result (core.result.Result (Option Invalid) eval.storage.Stop × M)) ⦃ r =>
      EndsAt m live prior r.1 r.2 (Said (artifactOf p a)
        ((∀ d ∈ (artifactOf p a).measures, d.Named ∧ d.Counted) ∧
          ∀ i < (artifactOf p a).measures.length, ((artifactOf p a).dim i).Fits64)) ⦄ := by
  obtain ⟨b,run,is⟩ := measures_decides p
  simp only [run,bind_ok]
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false,spec_ok]
    refine EndsAt.here here paid ?_
    simp only [Bool.false_eq_true,false_iff] at is
    show ∃ d ∈ (artifactOf p a).measures, ¬ (d.Named ∧ d.Counted)
    by_contra none
    exact is fun d hd => by_contra fun bad => none ⟨d,hd,bad⟩
  | true =>
    have good := is.mp rfl
    obtain ⟨⟨r,next⟩,dims,ended⟩ := spec_imp_exists
      (dimensions_ends physical here paid p a named room good)
    simp only [ite_true,dims,bind_ok,uncurry]
    cases r with
    | Err reason =>
      simp only [branch_err,residual_err,bind_ok,spec_ok]
      exact EndsAt.stopped ended
    | Ok fit =>
      simp only [branch_ok,bind_ok]
      cases fit with
      | true =>
        simp only [ite_true,spec_ok]
        exact EndsAt.kept ended fun h => ⟨good,h.mp rfl⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false,spec_ok]
        refine EndsAt.kept ended fun h => ?_
        simp only [Bool.false_eq_true,false_iff] at h
        show ∃ i < (artifactOf p a).measures.length, ¬ ((artifactOf p a).dim i).Fits64
        by_contra none
        exact h fun i hi => by_contra fun bad => none ⟨i,hi,bad⟩

theorem declarations_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (p : ir.program.Program)
    (a : ir.annotations.Annotations)
    (room : p.measures.val.length < nameLimit → p.measures.val.length ≤ measuresRoom) :
    declarations host state p ⦃ r =>
      EndsAt m live prior r.1 r.2
        (Said (artifactOf p a) (DeclarationsValid (artifactOf p a))) ⦄ := by
  have sizes : (artifactOf p a).root = p.root.val ∧
      (artifactOf p a).definitions.length = p.definitions.val.length ∧
      (artifactOf p a).measures.length = p.measures.val.length ∧
      (artifactOf p a).nodes.length = p.exprs.nodes.val.length := by simp [artifactOf]
  obtain ⟨atRoot,atDefs,atMeasures,atNodes⟩ := sizes
  have refuse (bad : ¬ (p.root.val < nameLimit ∧ p.definitions.val.length < nameLimit ∧
      p.measures.val.length < nameLimit ∧ p.exprs.nodes.val.length < nameLimit)) :
      EndsAt m live prior (.Ok (some Invalid.Program)) state
        (Said (artifactOf p a) (DeclarationsValid (artifactOf p a))) := by
    refine EndsAt.here here paid ?_
    show ¬ _
    rw [atRoot,atDefs,atMeasures,atNodes]
    exact bad
  unfold declarations
  simp only [input_named,bind_ok,decide_eq_true_eq,alloc.vec.Vec.len_val]
  split
  case isFalse bad => rw [spec_ok]; exact refuse fun h => bad h.1
  rename_i root
  split
  case isFalse bad => rw [spec_ok]; exact refuse fun h => bad h.2.1
  rename_i definitions
  split
  case isFalse bad => rw [spec_ok]; exact refuse fun h => bad h.2.2.1
  rename_i measures
  split
  case isFalse bad => rw [spec_ok]; exact refuse fun h => bad h.2.2.2
  rename_i nodes
  have nodes : p.exprs.nodes.val.length < nameLimit := nodes
  have size : p.exprs.nodes.len.val = p.exprs.nodes.val.length := by simp
  obtain ⟨⟨found,counts⟩,counted,verdict⟩ := spec_imp_exists (count_verdict p a)
  simp only [counted,bind_ok,uncurry]
  cases found with
  | some reason =>
    simp only [spec_ok]
    exact EndsAt.here here paid verdict
  | none =>
    obtain ⟨tables,rows,fields⟩ := verdict
    dsimp only at tables rows ⊢
    split
    case isFalse bad =>
      rw [spec_ok]
      exact EndsAt.here here paid (.inl (by rw [← rows]; omega))
    rename_i fewRows
    split
    case isFalse bad =>
      rw [spec_ok]
      exact EndsAt.here here paid (.inr (.inl (by rw [← tables]; omega)))
    rename_i fewTables
    have limit : EXPRESSION_LIMIT = ok nodeLimitWord := by rw [EXPRESSION_LIMIT]; rfl
    have max := nodeLimitWord_val
    obtain ⟨remaining,sub,rem⟩ := usize_sub_ok (x := nodeLimitWord) (y := p.exprs.nodes.len)
      (by scalar_tac)
    have rem : remaining.val = nameLimit - 1 - p.exprs.nodes.val.length := by
      rw [rem,max]; simp
    simp only [limit,sub,bind_ok]
    have pairs : (defsPairs p.definitions.val).length = counts.rows.val := by
      rw [rows,artifact_rowCount,defsPairs_length]
      rfl
    have distinct := artifact_distinctUnits p a
    have fewer : (artifactOf p a).distinctUnits ≤ counts.rows.val := by
      rw [distinct,← pairs]
      exact (List.dedup_sublist _).length_le
    have finish (allowed : p.exprs.nodes.val.length + (artifactOf p a).distinctUnits < nameLimit)
        (h : (∀ d ∈ (artifactOf p a).measures, d.Named ∧ d.Counted) ∧
          ∀ i < (artifactOf p a).measures.length, ((artifactOf p a).dim i).Fits64) :
        DeclarationsValid (artifactOf p a) := by
      have inside : ∀ D ∈ (artifactOf p a).definitions, ∃ d ∈ p.definitions.val,
          storedDefinition d = D := fun D hD => List.mem_map.mp hD
      refine ⟨by rw [atRoot,atDefs,atMeasures,atNodes]; exact ⟨root,definitions,measures,nodes⟩,
        ?_,?_,?_,by omega,by omega,by rw [atNodes]; exact allowed,h.1,h.2⟩
      · intro D hD
        obtain ⟨d,hd,rfl⟩ := inside D hD
        exact (fields d hd).1
      · intro D hD T hT
        obtain ⟨d,hd,rfl⟩ := inside D hD
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hT
        have good := (fields d hd).2 t ht
        exact ⟨good.1,by simpa [storedTable] using good.2.1⟩
      · intro D hD T hT r hr
        obtain ⟨d,hd,rfl⟩ := inside D hD
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hT
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
        exact ((fields d hd).2 t ht).2.2 x hx
    have said (allowed : p.exprs.nodes.val.length + (artifactOf p a).distinctUnits < nameLimit)
        {o : Option Invalid}
        (h : Said (artifactOf p a) ((∀ d ∈ (artifactOf p a).measures, d.Named ∧ d.Counted) ∧
          ∀ i < (artifactOf p a).measures.length, ((artifactOf p a).dim i).Fits64) o) :
        Said (artifactOf p a) (DeclarationsValid (artifactOf p a)) o := by
      cases o with
      | some => exact h
      | none => exact finish allowed h
    split
    · rename_i many
      obtain ⟨⟨r,next⟩,units,ended⟩ := spec_imp_exists (distinct_units_ends physical here paid p
        (by rw [pairs]; scalar_tac))
      simp only [units,bind_ok]
      cases r with
      | Err reason =>
        simp only [uncurry,branch_err,residual_err,bind_ok,spec_ok]
        exact EndsAt.stopped ended
      | Ok k =>
        obtain ⟨events,alive,passed,value⟩ := EndsAt.opened ended
        rw [← distinct] at value
        simp only [uncurry,branch_ok,bind_ok]
        split
        · rename_i over
          rw [spec_ok]
          refine EndsAt.granted alive passed (.inr (.inr ?_))
          show nameLimit ≤ (artifactOf p a).nodes.length + _
          rw [atNodes]
          have : remaining.val < k.val := over
          omega
        · rename_i within
          have within : k.val ≤ remaining.val := le_of_not_gt within
          refine spec_mono (measures_part physical alive passed p a measures (room measures)) ?_
          rintro ⟨r,last⟩ rest
          exact EndsAt.extend (EndsAt.mono rest fun _ _ h => said (by omega) h)
    · rename_i few
      have few : counts.rows.val ≤ remaining.val := le_of_not_gt few
      refine spec_mono (measures_part physical here paid p a measures (room measures)) ?_
      rintro ⟨r,last⟩ rest
      exact EndsAt.mono rest fun _ _ h => said (by omega) h

end Lemma.Link.Admission
