module
public import Proofs.Admission.Targets

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Admission
open ControlFlow HeapSpec plan.admission.evidence

variable {M T : Type} {host : eval.storage.Storage M}

private def registerStep (host : eval.storage.Storage M) (entries : alloc.vec.Vec T)
    (key : T → TargetKey) (get : Uses → Targets) (put : Uses → Targets → Uses)
    (self : Uses) (s : M) (i : Usize) (unique : Bool) :
    Result (ControlFlow (Uses × M × Usize × Bool)
      (core.result.Result Bool eval.storage.Stop × Uses × M)) := do
  if unique then
    if i < entries.len then
      let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) entries i
      let (r,t,next) ← Targets.register host (get self) s (key x)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let j ← i + 1#usize
        ok (cont (put self t,next,j,val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let failure ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Bool (core.convert.FromSame eval.storage.Stop) residual
        ok (done (failure,put self t,next))
    else ok (done (.Ok unique,self,s))
  else ok (done (.Ok unique,self,s))

private theorem registerLoop (law : KeepsCells host) (entries : alloc.vec.Vec T)
    (key : T → TargetKey) (get : Uses → Targets) (put : Uses → Targets → Uses)
    (set : ∀ u t, get (put u t) = t)
    (other : Uses → Prop) (preserves : ∀ u t, other u → other (put u t))
    {hit : TargetKey → Prop} {u final : Uses} {s f : M} {i : Usize} {unique : Bool}
    (init : Tracks (get u) ((entries.val.take i.val).map key) hit)
    (inv : other u)
    (run : loop (fun (u,s,i,b) => registerStep host entries key get put u s i b)
      (u,s,i,unique) = ok (.Ok true,final,f)) :
    Tracks (get final) (entries.val.map key) hit ∧ other final := by
  rw [loop] at run
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp run
  cases unique with
  | false =>
    simp [registerStep,ok.injEq] at call
    subst step
    simp [ok.injEq] at rest
  | true =>
    simp only [registerStep,ite_true] at call
    by_cases more : i < entries.len
    · have lt : i.val < entries.val.length := by scalar_tac
      have read := List.getElem?_eq_getElem lt
      simp only [more,ite_true,vec_index_ok read,bind_ok] at call
      obtain ⟨⟨decision,t,z⟩,reg,body⟩ := (bind_eq_ok ..).mp call
      cases decision with
      | Err =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,ok.injEq] at body
        subst step
        simp [ok.injEq] at rest
      | Ok b =>
        obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc,ok.injEq] at body
        subst step
        cases b with
        | false =>
          change loop (fun (u,s,i,b) => registerStep host entries key get put u s i b) (put u t,z,j,false) = _ at rest
          rw [loop] at rest
          simp [registerStep,ok.injEq] at rest
        | true =>
          have next := init.register law (by simp [min_eq_left (le_of_lt lt)]; scalar_tac) reg
          refine registerLoop law entries key get put set other preserves
            (u := put u t) (s := z) (i := j) (unique := true) ?_ (preserves u t inv) rest
          have hj : j.val = i.val + 1 := by simpa using eq
          rw [set,hj,List.take_add_one,read]
          simpa only [List.map_append,Option.toList_some,List.map_cons,List.map_nil] using next
    · have le : entries.val.length ≤ i.val := by scalar_tac
      simp [more,ok.injEq] at call
      subst step
      cases ok_injective rest
      exact ⟨by simpa [List.take_of_length_le le] using init,inv⟩
termination_by entries.val.length - i.val
decreasing_by simp at eq; omega

def memberKey (x : ir.annotations.MemberAnn) : TargetKey := (x.definition,x.label,0#usize)
def unitKey (x : ir.annotations.SizeAnn) : TargetKey := (x.definition,x.measure,x.unit)
def rankKey (x : ir.annotations.UnitRank) : TargetKey := (x.definition,x.measure,x.unit)

structure Registered (a : ir.annotations.Annotations) (u : Uses)
    (member unit : TargetKey → Prop) : Prop where
  members : Tracks u.members (a.members.val.map memberKey) member
  units : Tracks u.units (a.sizes.val.map unitKey) unit
  ranks : Tracks u.ranks (a.unit_ranks.val.map rankKey) unit

def ZeroCounts (u : Uses) : Prop :=
  u.invalid = none ∧ u.trees = 0#u64 ∧ u.occurrences = 0#u64

theorem register_all (law : KeepsCells host) {a : ir.annotations.Annotations}
    {start u v w : Uses} {s s1 s2 s3 : M} {member unit : TargetKey → Prop}
    (m : Tracks start.members [] member) (r : Tracks start.units [] unit)
    (d : Tracks start.ranks [] unit) (zero : ZeroCounts start)
    (mcall : Uses.register_members host start s a = ok (.Ok true,u,s1))
    (ucall : Uses.register_units host u s1 a = ok (.Ok true,v,s2))
    (rcall : Uses.register_ranks host v s2 a = ok (.Ok true,w,s3)) :
    Registered a w member unit ∧ ZeroCounts w := by
  obtain ⟨hm,hu,hr,hz⟩ := registerLoop law a.members memberKey Uses.members
    (fun x t => {x with members := t}) (by intros; rfl)
    (fun x => Tracks x.units [] unit ∧ Tracks x.ranks [] unit ∧ ZeroCounts x)
    (fun _ _ h => h) (hit := member) (u := start) (s := s) (i := 0#usize) (unique := true)
    (by simpa using m) ⟨r,d,zero⟩ (final := u) (f := s1) mcall
  obtain ⟨hu,hm,hr,hz⟩ := registerLoop law a.sizes unitKey Uses.units
    (fun x t => {x with units := t}) (by intros; rfl)
    (fun x => Tracks x.members (a.members.val.map memberKey) member ∧
      Tracks x.ranks [] unit ∧ ZeroCounts x)
    (fun _ _ h => h) (hit := unit) (u := u) (s := s1) (i := 0#usize) (unique := true)
    (by simpa using hu) ⟨hm,hr,hz⟩ (final := v) (f := s2) ucall
  obtain ⟨hr,hm,hu,hz⟩ := registerLoop law a.unit_ranks rankKey Uses.ranks
    (fun x t => {x with ranks := t}) (by intros; rfl)
    (fun x => Tracks x.members (a.members.val.map memberKey) member ∧
      Tracks x.units (a.sizes.val.map unitKey) unit ∧ ZeroCounts x)
    (fun _ _ h => h) (hit := unit) (u := v) (s := s2) (i := 0#usize) (unique := true)
    (by simpa using hr) ⟨hm,hu,hz⟩ (final := w) (f := s3) rcall
  exact ⟨⟨hm,hu,hr⟩,hz⟩

end Lemma.Link.Admission
