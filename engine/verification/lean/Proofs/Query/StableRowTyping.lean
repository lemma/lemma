module
public import Proofs.Query.StableRowProgram

@[expose] public section
namespace Lemma.Ir.RowFork

variable {n d : Nat}

theorem instance_ok (h : d ≤ n) (i : Nat) : Elem.WF (program n) i (.inst {d}) := by
  simp [Elem.WF,length]
  omega

theorem project_type {Γ : Scope} {e : Expr} (h : d ≤ n)
    (op : Typed (program n) Γ e (.elem (.inst {d}))) :
    Typed (program n) Γ (.project e 0 {d} flag) flag := by
  refine .project op ?_ trivial
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  exact ⟨_, level_type h, .refl _⟩

theorem body_type (h : d ≤ n) : Typed (program n) ⟨d,[]⟩ (body d) flag := by
  cases d with
  | zero => exact .boolean
  | succ f =>
    have call_ok (site : Nat) : Typed (program n) ⟨f+1,[]⟩ (branch f site) flag :=
      project_type (d := f) (by omega) (.apply (by simp) (by simp) (instance_ok (by omega) (f+1)))
    exact .and (by simp [call_ok,show Ty.elem .boolean = flag from rfl])

theorem rows_ok (n : Nat) : Typed (program n) ⟨n+1,[]⟩ (rows n).expr (rows n).ty := by
  have wf := instance_ok (n := n) le_rfl (n+1)
  refine .given (rows_type n) wf ?_
  intro f eq
  cases eq
  exact .list (by simp) wf

theorem choice_type (n : Nat) : Typed (program n) ⟨n+1,[]⟩ (choice n) flag := by
  refine .choose (project_type le_rfl (.first (.name (rows_type n) (instance_ok le_rfl (n+1))))) ?_ ?_ trivial
  · intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact .name (guard_type n) trivial
  · intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact .boolean

theorem body_occ (f : Nat) :
    Expr.occ (levelAnn (f+1)) (body (f+1)) =
      [(body (f+1),false,levelAnn (f+1)),(branch f 0,false,call f),(.apply f 0 [],false,leaf),
       (branch f 1,false,call f),(.apply f 1 [],false,leaf)] := by
  rfl

theorem choice_occ (n : Nat) : Expr.occ (choiceAnn n) (choice n) =
    [(choice n,false,choiceAnn n),(field n,false,projectAnn n),
     (.first (.name 1),false,.node 3 0 [.node 2 0 []]),(.name 1,false,.node 2 0 []),
     (.name 0,false,.node 1 0 []),(.boolean true,false,leaf)] := by
  rfl

theorem level_ok (h : d ≤ n) :
    (program n).DefinitionOk (annotations n) d (level d) := by
  refine ⟨by simp [Program.ShapeOk, Program.KeyOk, level], ?_, by simp [level]⟩
  intro m hm
  obtain rfl : m = result (body d) := List.mem_singleton.mp hm
  refine ⟨trivial,by simp [result,flag],by simp [result,flag],body_type h,?_,?_,?_,
    ⟨_,level_at h,rfl⟩,fun _ => rfl,fun h => (h rfl).elim⟩
  · change ∀ x ∈ Expr.occ ((annotations n).member d 0) (body d), x.1.IsGiven → x.1 = body d
    rw [level_ann h]
    cases d with
    | zero =>
      rw [show Expr.occ (levelAnn 0) (body 0) = [(body 0,false,leaf)] from rfl]
      simp
    | succ f =>
      rw [body_occ]
      simp [Expr.IsGiven,branch]
  · cases d <;> simp [result,body]
  · cases d <;> simp [result,body]

theorem root_ok (n : Nat) :
    (program n).DefinitionOk (annotations n) (n+1) (root n) := by
  refine ⟨by simp [Program.ShapeOk,Program.KeyOk,root,guard,result,rows,entry], ?_, by simp [root]⟩
  intro m hm
  simp only [root,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · refine ⟨trivial,by simp [guard,result,flag],by simp [guard,result,flag],
      .given (guard_type n) trivial (by simp),?_,by simp [guard,result],?_,
      ⟨_,root_at n,rfl⟩,fun _ => rfl,fun h => (h rfl).elim⟩
    · change ∀ x ∈ Expr.occ ((annotations n).member (n+1) 0) guard.expr, x.1.IsGiven → x.1 = guard.expr
      rw [(root_ann n).1,show Expr.occ leaf guard.expr = [(guard.expr,false,leaf)] from rfl]
      simp
    · simp [guard,result,flag,Ty.instDefs,Elem.instDefs]
  · refine ⟨instance_ok le_rfl (n+1),by simp [rows],by simp [rows],rows_ok n,
      ?_,by simp [rows],by simp [rows],⟨_,root_at n,rfl⟩,fun _ => rfl,fun h => (h rfl).elim⟩
    change ∀ x ∈ Expr.occ ((annotations n).member (n+1) 1) (rows n).expr, x.1.IsGiven → x.1 = (rows n).expr
    rw [(root_ann n).2.1,show Expr.occ rowAnn (rows n).expr =
      [((rows n).expr,false,rowAnn),(.list [] (.inst {n}),false,leaf)] from rfl]
    simp [Expr.IsGiven]
  · refine ⟨trivial,by simp [entry,flag],by simp [entry,flag],choice_type n,
      ?_,by simp [entry,choice],by simp [entry,choice],⟨_,root_at n,rfl⟩,
      fun _ => rfl,fun h => (h rfl).elim⟩
    change ∀ x ∈ Expr.occ ((annotations n).member (n+1) 2) (choice n), x.1.IsGiven → x.1 = choice n
    rw [(root_ann n).2.2,choice_occ]
    simp [field,Expr.IsGiven]

theorem typing (n : Nat) : WellTyped (program n) (annotations n) := by
  refine ⟨by rw [length]; exact Nat.lt_succ_self _,by simp [Program.MeasureOk,program],?_⟩
  intro d D h
  rcases cases_def h with ⟨rfl,rfl⟩ | ⟨hd,rfl⟩
  · exact root_ok n
  · exact level_ok hd

end Lemma.Ir.RowFork
