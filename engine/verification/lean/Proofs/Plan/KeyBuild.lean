module
public import Proofs.Plan.KeyMaterial

/-! Storage for the key of a list's first definition. The other definitions
are checked against these parts without copying their keys. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.KeyMaterial

open plan.premises plan.measures ir.syntax

variable {M : Type} {c : CopyTrace M} {prior : List Event} {state : M}
    {s : BinderStorage} {ds : TableBuffer M (Usize × I64)}
    {ks : TableBuffer M KeyPart}

def cost (s : BinderStorage) : Option KeyPart → List Event
  | none => []
  | some p => s.keyPart p

theorem build_part (dim : c.Fresh ds s.dimension) (here : c.live state prior) (e : Elem) :
    c.Returns (prior ++ cost s (part e)) (plan.types.try_key_part_of ds e state) (part e) := by
  cases e
  case' Range r => cases r
  all_goals try
    simp only [part,cost,BinderStorage.keyPart,BinderStorage.part,List.append_nil,plan.types.try_key_part_of]
    exact CopyTrace.done _ here
  all_goals
    rename_i m
    apply (CopyTrace.measure dim here m).map
    · intro next call
      simp [plan.types.try_key_part_of,part,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro next reason call
      simp [plan.types.try_key_part_of,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem build_label (dim : c.Fresh ds s.dimension) (here : c.live state prior)
    (d : ir.program.Definition) (l : Usize) :
    c.Returns (prior ++ cost s (atLabel d l)) (key_part_of_label ds d l state) (atLabel d l) := by
  obtain ⟨o,call,rel⟩ := spec_imp_exists (typ_find_member d l)
  unfold key_part_of_label atLabel
  cases o with
  | none =>
    simp [call,rel,cost]
    exact CopyTrace.done _ here
  | some i =>
    obtain ⟨m,read,found⟩ := rel
    simp only [call,bind_ok,found,Option.bind_some,Lemma.Machine.scan_vec_index_ok _ _ _ read]
    cases m.ty with
    | Elem e => exact build_part dim here e
    | _ =>
      simp only [cost,List.append_nil]
      exact CopyTrace.done _ here

theorem build_loop (d : ir.program.Definition) (acc : alloc.vec.Vec KeyPart) (i : Usize)
    (len : acc.val.length = i.val) :
    ∃ out : Option (alloc.vec.Vec KeyPart),
      out.map (·.val) = ((d.key.val.drop i.val).mapM (atLabel d)).map (acc.val ++ ·) ∧
      ∀ {M : Type} {c : CopyTrace M} {prior : List Event} {state : M}
        {s : BinderStorage} {ds : TableBuffer M (Usize × I64)},
      c.Fresh ds s.dimension → c.live state prior →
      c.Returns (prior ++ events s d (d.key.val.drop i.val))
        (key_parts_loop ds d.members d.key d.tables state acc i true) out := by
  by_cases lt : i.val < d.key.val.length
  · have within : i < alloc.vec.Vec.len d.key := lt
    have read := Lemma.Machine.scan_vec_index_ok d.key i _ (List.getElem?_eq_getElem lt)
    obtain ⟨j,inc,jval⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have jval : j.val = i.val + 1 := by rw [jval]; rfl
    rw [List.drop_eq_getElem_cons lt]
    generalize d.key.val[i.val] = label at read ⊢
    cases first : atLabel d label with
    | none =>
      refine ⟨none,by simp [first],?_⟩
      intro M c prior state s ds dim here
      have call := build_label dim here d label
      rw [first] at call
      simp only [cost,List.append_nil] at call
      simp only [events,first,List.append_nil]
      apply call.map
      · intro next step
        unfold key_parts_loop
        rw [loop.eq_def]
        simp only [key_parts_loop.body,within,ite_true,read,bind_ok,step,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,inc]
        rw [loop.eq_def]
        simp
      · intro next reason denied
        unfold key_parts_loop
        rw [loop.eq_def]
        simp [key_parts_loop.body,within,read,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    | some p =>
      have size : acc.val.length < Usize.max := by have := d.key.property; omega
      obtain ⟨mid,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec acc p size)
      obtain ⟨out,eq,recCall⟩ := build_loop d mid j (by simp [contents,jval,len])
      refine ⟨out,?_,?_⟩
      · rw [eq,contents,jval]
        cases rest : (d.key.val.drop (i.val + 1)).mapM (atLabel d) <;> simp [first,rest]
      intro M c prior state s ds dim here
      have call := build_label dim here d label
      rw [first] at call
      simp only [events,first,← List.append_assoc]
      apply call.thenCall
      · intro next step alive
        have rest := recCall dim alive
        unfold key_parts_loop
        rw [loop.eq_def]
        simp only [key_parts_loop.body,within,ite_true,read,bind_ok,step,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,push,inc]
        unfold key_parts_loop at rest
        rwa [jval] at rest
      · intro next reason denied
        unfold key_parts_loop
        rw [loop.eq_def]
        simp [key_parts_loop.body,within,read,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
  · have last : ¬ i < alloc.vec.Vec.len d.key := lt
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt lt)]
    refine ⟨some acc,by simp,?_⟩
    intro M c prior state s ds dim here
    unfold key_parts_loop
    rw [loop.eq_def]
    simp only [key_parts_loop.body,last,ite_true,ite_false,events,List.append_nil,bind_ok]
    exact CopyTrace.done _ here
termination_by d.key.val.length - i.val
decreasing_by omega

def writes (s : BinderStorage) (d : ir.program.Definition) : List Event :=
  freshEvents d.key.val.length s.key ++ events s d d.key.val

theorem build (d : ir.program.Definition) :
    ∃ out : Option (alloc.vec.Vec KeyPart),
      out.map (·.val) = d.key.val.mapM (atLabel d) ∧
      ∀ {M : Type} {c : CopyTrace M} {prior : List Event} {state : M}
        {s : BinderStorage} {ds : TableBuffer M (Usize × I64)} {ks : TableBuffer M KeyPart},
      c.Fresh ds s.dimension → c.Fresh ks s.key → c.live state prior →
      c.Returns (prior ++ writes s d) (key_parts ks ds d state) out := by
  obtain ⟨out,eq,loopCall⟩ := build_loop d (alloc.vec.Vec.new _) 0#usize (by simp)
  refine ⟨out,by simpa using eq,?_⟩
  intro M c prior state s ds ks dim parts here
  have slotCall := parts here (alloc.vec.Vec.len d.key)
  rw [show (alloc.vec.Vec.len d.key).val = d.key.val.length by simp] at slotCall
  rw [writes,← List.append_assoc]
  apply slotCall.thenCall
  · intro next call alive
    simpa [key_parts,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch] using
      loopCall dim alive
  · intro next reason denied
    simp [key_parts,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Link.KeyMaterial
