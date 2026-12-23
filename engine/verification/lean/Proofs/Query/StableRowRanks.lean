module
public import Proofs.Query.StableRowTyping

@[expose] public section
namespace Lemma.Ir.RowFork

variable {n d : Nat}

theorem roots_level (h : d ≤ n) : (level d).roots (annotations n) d = [(body d,levelAnn d)] := by
  simp [Definition.roots,Definition.rootsOf,level,result,level_ann h]

theorem roots_root (n : Nat) : (root n).roots (annotations n) (n+1) =
    [(guard.expr,leaf),((rows n).expr,rowAnn),(choice n,choiceAnn n)] := by
  simp [Definition.roots,Definition.rootsOf,root,guard,result,rows,entry,annotations]

theorem shape (n : Nat) : Shaped (program n) (annotations n) := by
  intro d D h r hr
  rcases cases_def h with ⟨rfl,rfl⟩ | ⟨hd,rfl⟩
  · rw [roots_root] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .node rfl (by simp [leaf,Ann.parts])
    · refine .node rfl ?_
      change ∀ p ∈ [(leaf,Expr.list [] (.inst {n}))], Ann.Fits p.1 p.2
      simp only [List.mem_singleton,forall_eq]
      exact .node rfl (by simp [leaf,Ann.parts])
    · refine .node rfl ?_
      simp only [choice,choiceAnn,Ann.parts,Expr.parts,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.not_mem_nil,
        or_false]
      rintro p (rfl | rfl | rfl)
      · refine .node rfl ?_
        change ∀ p ∈ [(Ann.node 3 0 [.node 2 0 []],Expr.first (.name 1))], Ann.Fits p.1 p.2
        simp only [List.mem_singleton,forall_eq]
        refine .node rfl ?_
        change ∀ p ∈ [(Ann.node 2 0 [],Expr.name 1)], Ann.Fits p.1 p.2
        simp only [List.mem_singleton,forall_eq]
        exact .node rfl (by simp [Ann.parts])
      · exact .node rfl (by simp [Ann.parts])
      · exact .node rfl (by simp [leaf,Ann.parts])
  · rw [roots_level hd] at hr
    obtain rfl := List.mem_singleton.mp hr
    cases d with
    | zero => exact .node rfl (by simp [levelAnn,leaf,Ann.parts])
    | succ f =>
      have fits (j : Nat) : Ann.Fits (call f) (branch f j) := by
        refine .node rfl ?_
        change ∀ p ∈ [(leaf,Expr.apply f j [])], Ann.Fits p.1 p.2
        simp only [List.mem_singleton,forall_eq]
        exact .node rfl (by simp [leaf,Ann.parts])
      refine .node rfl ?_
      change ∀ p ∈ [(call f,branch f 0),(call f,branch f 1)], Ann.Fits p.1 p.2
      simp [fits]

theorem level_ranked (h : d ≤ n) :
    Ranked (program n) (annotations n) ⟨d,[]⟩ [] (body d) (levelAnn d) := by
  cases d with
  | zero => exact .plain trivial rfl (by simp [body,Expr.parts]) (by simp [body,Expr.parts])
  | succ f =>
    have call_rank (j : Nat) : Ranked (program n) (annotations n) ⟨f+1,[]⟩ [] (branch f j) (call f) := by
      refine .project (al := leaf) rfl (.inl (Nat.zero_lt_succ _))
        (.apply rfl (by simp) (by simp) (by simp)) ?_
      intro d hd
      obtain rfl := Finset.mem_singleton.mp hd
      left
      rw [level_ann (by omega),level_rank]
      exact Nat.lt_succ_self _
    refine .plain trivial rfl ?_ ?_
    · simp [body,levelAnn,Expr.parts,Ann.parts,Ann.Below,Ann.rank,call]
    · simp [body,levelAnn,Expr.parts,Ann.parts,call_rank]

theorem root_ranked (n : Nat) :
    ∀ r ∈ (root n).roots (annotations n) (n+1),
      Ranked (program n) (annotations n) ⟨n+1,[]⟩ [] r.1 r.2 := by
  rw [roots_root]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro r (rfl | rfl | rfl)
  · exact .given (guard_type n) rfl (by simp) (by simp)
  · refine .given (rows_type n) rfl ?_ ?_
    · simp [rowAnn,leaf,Ann.parts,Ann.rank]
    · simp only [rowAnn,Ann.parts,Option.toList_some,List.zip_cons_cons,List.zip_nil_left,
        List.mem_singleton,forall_eq]
      exact .plain trivial rfl (by simp [Expr.parts]) (by simp [Expr.parts])
  · have use_rows : Ranked (program n) (annotations n) ⟨n+1,[]⟩ [] (.name 1) (.node 2 0 []) :=
      .name rfl (.inl (by rw [(root_ann n).2.1]; exact Nat.lt_succ_self _))
    have head : Ranked (program n) (annotations n) ⟨n+1,[]⟩ [] (.first (.name 1)) (.node 3 0 [.node 2 0 []]) :=
      .plain trivial rfl (by simp [Expr.parts,Ann.parts,Ann.Below,Ann.rank])
        (by simp [Expr.parts,Ann.parts,use_rows])
    have proj : Ranked (program n) (annotations n) ⟨n+1,[]⟩ [] (field n) (projectAnn n) := by
      refine .project rfl (.inl (by simp [projectAnn,Ann.rank])) head ?_
      intro d hd
      obtain rfl := Finset.mem_singleton.mp hd
      left
      rw [level_ann le_rfl,level_rank]
      simp [projectAnn,Ann.rank]
    have use_guard : Ranked (program n) (annotations n) ⟨n+1,[]⟩ [] (.name 0) (.node 1 0 []) :=
      .name rfl (.inl (by rw [(root_ann n).1]; exact Nat.lt_succ_self _))
    have yes : Ranked (program n) (annotations n) ⟨n+1,[]⟩ [] (.boolean true) leaf :=
      .plain trivial rfl (by simp [Expr.parts]) (by simp [Expr.parts])
    refine .plain trivial rfl ?_ ?_
    · simp [choice,choiceAnn,Expr.parts,Ann.parts,Ann.Below,Ann.rank,projectAnn,leaf]
    · simp [choice,choiceAnn,Expr.parts,Ann.parts,proj,use_guard,yes]

theorem ranked (n : Nat) : RankedProgram (program n) (annotations n) := by
  intro d D h
  rcases cases_def h with ⟨rfl,rfl⟩ | ⟨hd,rfl⟩
  · exact ⟨root_ranked n,by simp [root]⟩
  · exact ⟨by simp [roots_level hd,level_ranked hd],by simp [level]⟩

end Lemma.Ir.RowFork
