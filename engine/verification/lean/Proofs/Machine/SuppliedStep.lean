module
public import Proofs.Machine.Supplied
public import Proofs.Machine.KnownValue

/-! Resolve the same request entry after the instance walk has extended the
heap. The frame and key identify the member independently of that walk. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Encode Lemma.eval

theorem supplied_member_ext {ctx : context.Ctx} {h h' : heap.Heap} {f l : Usize}
    {Φ : Frame} (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ)
    (ext : HeapExtends h h') :
    given.supplied_member ctx h' f l = given.supplied_member ctx h f l := by
  obtain ⟨inst,read,valid⟩ := s1_spec_exists (gv_frame_instance frame)
  have again : cells.frame_instance h' f = ok inst := by
    cases frame with
    | root hc _ _ =>
      rw [given_frame_root_instance h f _ _ hc] at read
      exact (given_frame_root_instance h' f _ _ (ext.cell hc)).trans read
    | cons hc _ _ _ _ _ _ =>
      rw [given_frame_instance h f _ _ _ _ hc] at read
      exact (given_frame_instance h' f _ _ _ _ (ext.cell hc)).trans read
  generalize Φ.instance = I at valid
  cases valid with
  | mk hc _ _ _ _ =>
    simp only [given.supplied_member,read,again,bind_ok,
      given_instance_definition h inst _ _ _ hc,
      given_instance_definition h' inst _ _ _ (ext.cell hc)]

theorem supplied_step {ctx : context.Ctx} {h : heap.Heap} {c : Ctx}
    {memo : outcome.Memo} {es : List Entry} (model : StepEnvCore ctx h c memo es)
    {p : outcome.Place} {π : Place} (operand : PlaceRep ctx.program.exprs.nodes.val h p π)
    {l : Nat} {lu : Usize} (label : NatRep lu l)
    {D : Definition} {decl : MemberDecl}
    (definition : c.prog.definitions[π.frame.instance.definition]? = some D)
    (member : D.member l = some decl) (free : π.frame.instance.argument l = none)
    {value : ReqVal} (supplied : c.req (π.frame.instance.path ++ [.label l]) = some value)
    {key rv : Usize} (path : PathRep h key.val (π.frame.instance.path ++ [.label l]))
    (lookup : ctx.request.lookup key = ok (some rv))
    (fallback : Option Usize) (cursor : Usize) (known : given.KnownPaths) :
    ∃ src : given.Sup, SupRep ctx.program.exprs.nodes.val h src π.frame π.frame.instance l decl.ty ∧
      given.supplied_member ctx h p.frame lu = ok src ∧
      given.step_given ctx h memo p (lu,fallback) cursor known =
        given.reads_top ctx h memo known src rv cursor := by
  have valid := model.2.1.2.2.1
  obtain ⟨selected,read,meaning⟩ := supplied_value_ok model.1 valid operand label
  cases selected with
  | none => simp [free,supplied] at meaning
  | some id =>
    obtain ⟨_,_,other,_,_,hp,call⟩ := meaning
    have same : other = key := UScalar.eq_of_val_eq (given_pathRep_inj valid hp path)
    subst other
    rw [lookup] at call
    cases ok_injective call
    obtain ⟨inst,instEq,instRep⟩ := s1_spec_exists (gv_frame_instance operand.1)
    obtain ⟨d,dEq,defRep⟩ := s1_spec_exists (gv_instance_definition instRep)
    obtain ⟨o,fetch,rep⟩ := s1_spec_exists (given_member model.1.1 model.2.1.2.2.2.2 d lu)
    rw [defRep.1,definition] at rep
    simp only [label.1,member] at rep
    obtain ⟨mm,rfl,good⟩ := rep
    refine ⟨⟨p.frame,inst,d,lu,mm.ty⟩,
      ⟨operand.1,instRep,rfl,defRep,label,good.2.1⟩,?_,?_⟩
    · simp [given.supplied_member,instEq,dEq,fetch]
    unfold paths.supplied_value at read
    simp only [instEq,bind_ok] at read
    obtain ⟨arg,argument,read⟩ := (bind_eq_ok ..).mp read
    cases arg with
    | some t => simp [core.option.Option.is_some] at read
    | none =>
      simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false] at read
      obtain ⟨base,baseEq,read⟩ := (bind_eq_ok ..).mp read
      obtain ⟨hit,find,read⟩ := (bind_eq_ok ..).mp read
      cases hit with
      | none => simp at read
      | some found =>
        change ctx.request.lookup found = ok (some _) at read
        simp [given.step_given,given.input,instEq,argument,baseEq,
          plan.occurrences.Direct.Insts.Lemma_irEvalGivenInputKey.member_key,
          cells.path_push,heap.Heap.intern,find,read,dEq,fetch,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]

end Lemma.Machine
