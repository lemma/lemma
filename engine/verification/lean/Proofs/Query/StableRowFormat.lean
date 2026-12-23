module
public import Proofs.Query.StableRowAdmission

@[expose] public section
namespace Lemma.Ir.RowFork

variable {n d : Nat}

theorem mem_def {D : Definition} (h : D ∈ (program n).definitions) :
    D = root n ∨ ∃ d ≤ n, D = level d := by
  obtain ⟨d,h⟩ := List.mem_iff_getElem?.mp h
  rcases cases_def h with ⟨_,eq⟩ | ⟨hd,eq⟩
  · exact .inl eq
  · exact .inr ⟨d,hd,eq⟩

/-- All syntactic expressions of the program, including shared operands once. -/
def roots (n : Nat) : List Expr :=
  [guard.expr,(rows n).expr,.list [] (.inst {n}),choice n,field n,.first (.name 1),
    .name 1,.name 0,.boolean true]
def branchExprs (d : Nat) : List Expr :=
  [body (d+1),branch d 0,branch d 1,.apply d 0 [],.apply d 1 []]
def syntaxOf (n : Nat) := roots n ++ (List.range n).flatMap branchExprs

theorem mem_syntax {e : Expr} :
    e ∈ syntaxOf n ↔ e ∈ roots n ∨ ∃ d < n, e ∈ branchExprs d := by simp [syntaxOf]

theorem syntax_parts {e p : Expr} (he : e ∈ syntaxOf n) (hp : p ∈ e.parts) : p ∈ syntaxOf n := by
  rw [mem_syntax] at he ⊢
  rcases he with h | ⟨d,hd,h⟩
  · left
    simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [roots,guard,result,rows,choice,field,Expr.parts] at hp ⊢ <;> grind
  · right
    refine ⟨d,hd,?_⟩
    simp only [branchExprs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp [branchExprs,body,branch,Expr.parts] at hp ⊢ <;> grind

theorem has_syntax (n : Nat) : ∀ e, (program n).HasExpr e → e ∈ syntaxOf n := by
  rintro e ⟨D,hD,hm⟩
  have empty : D.tables = [] := by
    rcases mem_def hD with rfl | ⟨_,_,rfl⟩ <;> rfl
  rcases hm with ⟨m,hm,sub⟩ | ⟨t,ht,_⟩
  · have expr : m.expr ∈ syntaxOf n := by
      rw [mem_syntax]
      rcases mem_def hD with rfl | ⟨d,hd,rfl⟩
      · left
        simp only [root,List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl | rfl <;> simp [roots,entry]
      · obtain rfl := List.mem_singleton.mp hm
        cases d with
        | zero => exact .inl (by simp [roots,result,body])
        | succ d => exact .inr ⟨d,hd,List.mem_cons_self⟩
    exact sub.head_induction_on expr fun hp _ ih => syntax_parts ih hp
  · simp [empty] at ht

theorem syntax_length (n : Nat) : (syntaxOf n).length = 9+n*5 := by
  simp [syntaxOf,roots,List.length_flatMap,branchExprs]
  omega

theorem syntax_bounds (small : n ≤ 62) {e : Expr} (he : (program n).HasExpr e) :
    e.Named ∧ e.Counted ∧ Expr.Below 62 e ∧ e.parts.length ≤ 3 := by
  have h := (mem_syntax.mp (has_syntax n e he))
  rcases h with h | ⟨d,hd,h⟩
  · simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [guard,result,rows,choice,field,flag,Expr.Named,Expr.Counted,Expr.CountedSelf,
        Expr.Below,Expr.parts,Ty.Named,Ty.Counted,Ty.Below,Elem.Named,Elem.Counted,
        Elem.Below,nameLimit] <;> omega
  · simp only [branchExprs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp [body,branch,flag,Expr.Named,Expr.Counted,Expr.CountedSelf,Expr.Below,Expr.parts,
        Ty.Named,Ty.Counted,Ty.Below,Elem.Named,Elem.Counted,Elem.Below,nameLimit] <;> omega

theorem member_bound {D : Definition} (h : D ∈ (program n).definitions) :
    D.tables = [] ∧ D.key = [] ∧ D.members.length ≤ 3 ∧ ∀ m ∈ D.members, m.rowArguments = [] := by
  rcases mem_def h with rfl | ⟨d,_,rfl⟩ <;> simp [level,root,guard,result,rows,entry]

theorem sum_cap {α : Type} {L : List α} {f : α → Nat} {b : Nat} (h : ∀ x ∈ L, f x ≤ b) :
    (L.map f).sum ≤ L.length * b := by
  have h' := (L.map f).sum_le_length_nsmul b (by simpa using h)
  simpa using h'

theorem counts (n : Nat) :
    (program n).memberCount ≤ (n+2)*3 ∧ (program n).tableCount = 0 ∧
    (program n).rowCount = 0 ∧ (program n).rowArgumentCount = 0 := by
  rw [← length n]
  refine ⟨sum_cap (fun _ h => (member_bound h).2.2.1),?_,?_,?_⟩
  · exact Nat.eq_zero_of_le_zero ((sum_cap (b := 0) (fun _ h => by simp [(member_bound h).1])).trans (by simp))
  · exact Nat.eq_zero_of_le_zero ((sum_cap (b := 0) (fun _ h => by simp [(member_bound h).1])).trans (by simp))
  · refine Nat.eq_zero_of_le_zero (Program.rowArgumentCount_le.mpr ?_)
    intro D hD m hm
    simp [(member_bound hD).2.2.2 m hm]

end Lemma.Ir.RowFork
