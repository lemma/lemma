module
public import Proofs.Admission.Registration
public import Proofs.Admission.Validation

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir

namespace Lemma.Link.Admission
open HeapSpec plan.admission.evidence

structure Scanned (p : ir.program.Program) (a : ir.annotations.Annotations)
    (sizes : alloc.vec.Vec U64) (member unit : TargetKey → Prop)
    (counts : alloc.vec.Vec U64) (initial final : Uses) : Prop where
  length : counts.val.length = a.nodes.val.length
  earlier : Prefix a.nodes.val counts.val
  registered : Registered a initial member unit
  zero : ZeroCounts initial
  visited : evidence_loop1 p a.nodes a.members a.sizes a.unit_ranks
    (alloc.vec.Vec.deref sizes) counts true initial 0#usize = ok (true,final)
  members : final.members.complete = ok true
  units : final.units.complete = ok true
  ranks : final.ranks.complete = ok true
  valid : final.invalid = none
  expressions : final.occurrences.val < nameLimit
  trees : final.trees.val < nameLimit

theorem scanned {M : Type} {host : eval.storage.Storage M} {start finish : M}
    {p : ir.program.Program} {a : ir.annotations.Annotations} {sizes : alloc.vec.Vec U64}
    (law : KeepsCells host) (member unit : TargetKey → Prop)
    (accepted : plan.admission.evidence.evidence host start p a (alloc.vec.Vec.deref sizes) =
      ok (.Ok none, finish)) :
    ∃ counts initial final, Scanned p a sizes member unit counts initial final := by
  unfold plan.admission.evidence.evidence at accepted
  obtain ⟨⟨result,next,initial⟩,reserve,body⟩ := (bind_eq_ok ..).mp accepted
  cases result with
  | Err =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,ok.injEq] at body
  | Ok =>
    cases reserve_keeps law reserve
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
    obtain ⟨⟨counts,valid⟩,scan,rest⟩ := (bind_eq_ok ..).mp body
    cases valid with
    | false => simp [ok.injEq] at rest
    | true =>
      have spec := annotation_table a.nodes _ (by rfl : (alloc.vec.Vec.new U64).val = [])
      rw [scan, spec_ok] at spec
      obtain ⟨⟨r1,s1⟩,call1,rest⟩ := (bind_eq_ok ..).mp rest
      cases r1
      case Err =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,ok.injEq] at rest
      rename_i t1
      simp only [uncurry,bind_ok] at rest
      obtain ⟨⟨r2,s2⟩,call2,rest⟩ := (bind_eq_ok ..).mp rest
      cases r2
      case Err =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,ok.injEq] at rest
      rename_i t2
      simp only [uncurry,bind_ok] at rest
      obtain ⟨⟨r3,s3⟩,call3,rest⟩ := (bind_eq_ok ..).mp rest
      cases r3
      case Err =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,ok.injEq] at rest
      rename_i t3
      simp only [uncurry,bind_ok] at rest
      obtain ⟨⟨r4,u4,s4⟩,call4,rest⟩ := (bind_eq_ok ..).mp rest
      cases r4
      case Err =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,ok.injEq] at rest
      rename_i b4
      cases b4
      · simp [uncurry,ok.injEq] at rest
      simp only [uncurry,bind_ok,ite_true] at rest
      obtain ⟨⟨r5,u5,s5⟩,call5,rest⟩ := (bind_eq_ok ..).mp rest
      cases r5
      case Err =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,ok.injEq] at rest
      rename_i b5
      cases b5
      · simp [uncurry,ok.injEq] at rest
      simp only [uncurry,bind_ok,ite_true] at rest
      obtain ⟨⟨r6,u6,s6⟩,call6,rest⟩ := (bind_eq_ok ..).mp rest
      cases r6
      case Err =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,ok.injEq] at rest
      rename_i b6
      cases b6
      · simp [uncurry,ok.injEq] at rest
      simp only [uncurry,bind_ok,ite_true] at rest
      obtain ⟨⟨valid,final⟩,visited,rest⟩ := (bind_eq_ok ..).mp rest
      cases valid
      · simp [ok.injEq] at rest
      obtain ⟨b,hm,rest⟩ := (bind_eq_ok ..).mp rest
      cases b
      · simp [ok.injEq] at rest
      simp only [ite_true] at rest
      obtain ⟨b,hu,rest⟩ := (bind_eq_ok ..).mp rest
      cases b
      · simp [ok.injEq] at rest
      simp only [ite_true] at rest
      obtain ⟨b,hr,rest⟩ := (bind_eq_ok ..).mp rest
      cases b
      · simp [ok.injEq] at rest
      simp only [ite_true] at rest
      cases valid : final.invalid with
      | some => simp [valid,ok.injEq] at rest
      | none =>
        have reg := register_all law (Tracks.start (hit := member) law call1)
          (Tracks.start (hit := unit) law call2) (Tracks.start (hit := unit) law call3)
          ⟨rfl,rfl,rfl⟩ call4 call5 call6
        have top : (UScalar.cast .U64 core.num.U32.MAX).val = 4294967295 := by decide
        simp [valid,lift] at rest
        split at rest
        · simp [ok.injEq] at rest
        split at rest
        · simp [ok.injEq] at rest
        refine ⟨counts,u6,final,(spec rfl).1,(spec rfl).2,reg.1,reg.2,visited,hm,hu,hr,valid,?_,?_⟩
        all_goals unfold nameLimit; scalar_tac

def MemberDeclared (a : ir.annotations.Annotations) (P : Program) (k : TargetKey) : Prop :=
  (∃ D, P.definitions[k.1.val]? = some D ∧ ∃ m ∈ D.members, m.label = k.2.1.val) ∧
  ∀ x ∈ a.members.val, memberKey x = k → x.root.val < a.nodes.val.length

def UnitDeclared (a : ir.annotations.Annotations) (P : Program) (k : TargetKey) : Prop :=
  (∃ D, P.definitions[k.1.val]? = some D ∧ ∃ t ∈ D.tables, t.measure = k.2.1.val ∧
    ∃ r ∈ t.rows, r.name = k.2.2.val) ∧
  ∀ x ∈ a.sizes.val, unitKey x = k → x.root.val < a.nodes.val.length

theorem Scanned.targets {p : ir.program.Program} {a : ir.annotations.Annotations}
    {sizes counts : alloc.vec.Vec U64} {initial final : Uses} {P : Program}
    (scan : Scanned p a sizes (MemberDeclared a P) (UnitDeclared a P) counts initial final)
    (endState : Registered a final (MemberDeclared a P) (UnitDeclared a P)) :
    AnnAtSpots a P ∧
    (∀ m ∈ a.members.val, m.root.val < a.nodes.val.length) ∧
    (∀ s ∈ a.sizes.val, s.root.val < a.nodes.val.length) := by
  have hm := endState.members.complete scan.members
  have hu := endState.units.complete scan.units
  have hr := endState.ranks.complete scan.ranks
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun m h => (hm _ (List.mem_map_of_mem h)).1
  · exact fun s h => (hu _ (List.mem_map_of_mem h)).1
  · exact fun r h => (hr _ (List.mem_map_of_mem h)).1
  · exact fun m h => (hm _ (List.mem_map_of_mem h)).2 m h rfl
  · exact fun s h => (hu _ (List.mem_map_of_mem h)).2 s h rfl

end Lemma.Link.Admission
