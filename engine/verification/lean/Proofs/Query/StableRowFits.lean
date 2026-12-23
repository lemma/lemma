module
public import Proofs.Query.StableRowFormat
public import Proofs.Plan.TypingMachineIdx

@[expose] public section
namespace Lemma.Ir.RowFork

variable {n : Nat}

theorem names_fit (small : n ≤ 62) : (program n).Named := by
  refine ⟨show n+1 < nameLimit by unfold nameLimit; omega,by simp [program],?_,
    fun _ h => (syntax_bounds small h).1⟩
  intro D hD
  rcases mem_def hD with rfl | ⟨d,hd,rfl⟩ <;>
    simp [root,level,guard,rows,entry,result,flag,Ty.Named,Elem.Named,nameLimit]
  omega

theorem lengths_fit (small : n ≤ 62) : (program n).Counted := by
  obtain ⟨-,t,r,-⟩ := counts n
  refine ⟨by rw [length]; unfold nameLimit; omega,by exact show 0 < nameLimit by decide,
    by simp [program],?_,show (program n).rowCount < nameLimit from by rw [r]; decide,
    show (program n).tableCount < nameLimit from by rw [t]; decide,
    fun _ h => (syntax_bounds small h).2.1,syntaxOf n,has_syntax n,?_⟩
  · intro D hD
    rcases mem_def hD with rfl | ⟨d,hd,rfl⟩ <;>
      simp [root,level,guard,rows,entry,result,flag,Ty.Counted,Elem.Counted,nameLimit]
  · rw [syntax_length]
    unfold nameLimit
    omega

theorem word : 2^32 ≤ wordLimit := by
  rcases System.Platform.numBits_eq with h | h <;> rw [wordLimit,h]; decide

theorem size_fit (small : n ≤ 62) : (program n).size ≤ 64+192+319+124 := by
  obtain ⟨m,t,r,a⟩ := counts n
  have exprs := Program.expressions_le (has_syntax n)
  rw [syntax_length] at exprs
  have largest : (program n).largest ≤ 62 := by
    refine Program.largest_le (by decide) ?_ (fun _ h => (syntax_bounds small h).2.2.1)
    intro D hD
    rcases mem_def hD with rfl | ⟨d,hd,rfl⟩ <;>
      simp [root,level,guard,rows,entry,result,flag,Ty.Below,Elem.Below,small]
  rw [Program.size,length,show (program n).measures = [] from rfl,List.length_nil]
  omega

theorem program_fits (small : n ≤ 62) : (program n).Fits := by
  have := size_fit small
  refine ⟨lt_of_lt_of_le (by omega) word,names_fit small,lengths_fit small,?_⟩
  intro i j
  change -(2^63 : Int) ≤ (0 : Dimension) j ∧ (0 : Dimension) j < (2^63 : Int)
  simp

theorem on_spots (n : Nat) : Annotations.OnSpots (program n) (annotations n) := by
  refine ⟨?_,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  intro d l absent
  by_cases eq : d = n+1
  · subst d
    have no := absent _ (root_at n)
    match l with
    | 0 | 1 | 2 => contradiction
    | _+3 => simp [annotations]
  · by_cases inside : d ≤ n ∧ l = 0
    · obtain ⟨hd,rfl⟩ := inside
      have no := absent _ (level_at hd)
      contradiction
    · simp [annotations,eq,inside]

theorem named_ann (small : n ≤ 62) : Annotations.SpotsNamed (program n) (annotations n) := by
  have w := word
  have leaf_ok : leaf.Named := .node (by omega) (by omega) (by decide) (by simp)
  intro d D h
  rcases cases_def h with ⟨rfl,rfl⟩ | ⟨hd,rfl⟩
  · refine ⟨?_,by simp [root]⟩
    intro m hm
    simp only [root,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact (root_ann n).1.symm ▸ leaf_ok
    · change ((annotations n).member (n+1) 1).Named
      rw [(root_ann n).2.1]
      exact .node (by omega) (by omega) (by decide) (by simp [leaf_ok])
    · change ((annotations n).member (n+1) 2).Named
      rw [(root_ann n).2.2]
      have one : (Ann.node 1 0 []).Named := .node (by omega) (by omega) (by decide) (by simp)
      have two : (Ann.node 2 0 []).Named := .node (by omega) (by omega) (by decide) (by simp)
      have three : (Ann.node 3 0 [.node 2 0 []]).Named :=
        .node (by omega) (by omega) (by decide) (by simp [two])
      have proj : (projectAnn n).Named := .node (by omega) (by omega) (by decide) (by simp [three])
      exact .node (by omega) (by omega) (by simp [nameLimit]) (by simp [proj,one,leaf_ok])
  · refine ⟨?_,by simp [level]⟩
    intro m hm
    obtain rfl := List.mem_singleton.mp hm
    change ((annotations n).member d 0).Named
    rw [level_ann hd]
    cases d with
    | zero => exact leaf_ok
    | succ f =>
      have op : (call f).Named := .node (by omega) (by omega) (by decide) (by simp [leaf_ok])
      exact .node (by omega) (by omega) (by simp [nameLimit]) (by simp [op])

theorem spot_count (n : Nat) : Annotations.spotNodes (program n) (annotations n) ≤ (n+2)*9 := by
  rw [← length n,← List.length_zipIdx (i := 0)]
  refine sum_cap ?_
  rintro ⟨D,d⟩ mem
  obtain ⟨-,lt,eq⟩ := List.mem_zipIdx mem
  simp only [Nat.zero_add,Nat.sub_zero] at lt eq
  have h : (program n).definitions[d]? = some D := by rw [eq,List.getElem?_eq_getElem lt]
  rcases cases_def h with ⟨rfl,rfl⟩ | ⟨hd,rfl⟩
  · simp [root,guard,result,rows,entry,annotations,leaf,rowAnn,choiceAnn,projectAnn,Typing.Ann.size_node]
  · simp only [level,result,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,level_ann hd]
    cases d <;> simp [levelAnn,call,leaf,Typing.Ann.size_node]

theorem fits (small : n ≤ 62) : (context n).Fits := by
  refine ⟨program_fits small,⟨named_ann small,?_,on_spots n⟩,⟨[],by simp [context]⟩,by simp [context]⟩
  exact lt_of_le_of_lt (spot_count n) (lt_of_lt_of_le (by omega) nodeLimit_large)

end Lemma.Ir.RowFork
