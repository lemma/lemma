module
public import Proofs.Query.StableRowRanks
public import Proofs.Plan.ScopeResolves
public import Proofs.TotalExists

@[expose] public section
namespace Lemma.Ir.RowFork

variable {n d : Nat}

theorem resolves {P : Program} {Γ : Scope} {e : Expr} (plain : e.bodyOp? = none)
    (valid : P.NameOk Γ e) (children : ∀ p ∈ e.parts, P.Resolves Γ p) : P.Resolves Γ e := by
  refine (scopeA_resolves_iff ..).mpr ⟨valid,?_⟩
  intro Γ' p h
  cases h with
  | part _ hp => exact children _ hp
  | operand hb | body hb _ => rw [plain] at hb; cases hb

theorem level_resolves (h : d ≤ n) : (program n).Resolves ⟨d,[]⟩ (body d) := by
  cases d with
  | zero => exact resolves rfl trivial (by simp [body,Expr.parts])
  | succ f =>
    have branch_resolves (site : Nat) : (program n).Resolves ⟨f+1,[]⟩ (branch f site) := by
      refine resolves rfl ?_ ?_
      · simp [branch,Program.NameOk,level_type (n := n) (d := f) (by omega)]
      · intro p hp
        obtain rfl := List.mem_singleton.mp (show p ∈ [Expr.apply f site []] from hp)
        exact resolves rfl (by simp [Program.NameOk,length]; omega) (by simp [Expr.parts])
    exact resolves rfl trivial (by simp [body,Expr.parts,branch_resolves])

theorem root_resolves (n : Nat) : ∀ r ∈ (root n).roots (annotations n) (n+1),
    (program n).Resolves ⟨n+1,[]⟩ r.1 := by
  rw [roots_root]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro r (rfl | rfl | rfl)
  · exact resolves rfl (by simp [guard,result,Program.NameOk,guard_type]) (by simp [guard,result,Expr.parts])
  · refine resolves rfl (by simp [rows,Program.NameOk,rows_type]) ?_
    intro p hp
    obtain rfl : p = Expr.list [] (.inst {n}) := List.mem_singleton.mp hp
    exact resolves rfl trivial (by simp [Expr.parts])
  · have use_rows : (program n).Resolves ⟨n+1,[]⟩ (.name 1) :=
      resolves rfl (by simp [Program.NameOk,rows_type]) (by simp [Expr.parts])
    have head : (program n).Resolves ⟨n+1,[]⟩ (.first (.name 1)) :=
      resolves rfl trivial (by simp [Expr.parts,use_rows])
    have proj : (program n).Resolves ⟨n+1,[]⟩ (field n) :=
      resolves rfl (by simp [field,Program.NameOk,level_type (n := n) le_rfl]) (by simp [field,Expr.parts,head])
    have use_guard : (program n).Resolves ⟨n+1,[]⟩ (.name 0) :=
      resolves rfl (by simp [Program.NameOk,guard_type]) (by simp [Expr.parts])
    have yes : (program n).Resolves ⟨n+1,[]⟩ (.boolean true) :=
      resolves rfl trivial (by simp [Expr.parts])
    exact resolves rfl trivial (by simp [choice,Expr.parts,proj,use_guard,yes])

theorem occs_root (n : Nat) : (root n).occs (annotations n) (n+1) =
    [(guard.expr,false,leaf),((rows n).expr,false,rowAnn),(.list [] (.inst {n}),false,leaf)] ++
      Expr.occ (choiceAnn n) (choice n) := by
  rw [Definition.occs,roots_root,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  rfl

theorem occs_level (h : d ≤ n) :
    (level d).occs (annotations n) d = Expr.occ (levelAnn d) (body d) := by
  simp [Definition.occs,roots_level h]

theorem occs_zero : Expr.occ (levelAnn 0) (body 0) = [(body 0,false,leaf)] := rfl

theorem names (n d : Nat) (D : Definition) (h : (program n).definitions[d]? = some D) :
    (D.names (annotations n) d).Nodup := by
  unfold Definition.names
  rcases cases_def h with ⟨rfl,rfl⟩ | ⟨hd,rfl⟩
  · rw [occs_root,choice_occ]
    exact .nil
  · rw [occs_level hd]
    cases d with
    | zero => rw [occs_zero]; exact .nil
    | succ f =>
      rw [body_occ]
      exact show [0,1].Nodup by decide

theorem applications (n : Nat) :
    ∀ a ∈ (program n).applications (annotations n),
      a.2.1 < a.1 ∧ a.1 ≤ n ∧ a.2.2.2.1 = false := by
  intro a ha
  obtain ⟨⟨D,d⟩,zipped,happ⟩ := List.mem_flatMap.mp ha
  obtain ⟨-,lt,eq⟩ := List.mem_zipIdx zipped
  simp only [Nat.zero_add,Nat.sub_zero] at lt eq
  have h : (program n).definitions[d]? = some D := by rw [eq,List.getElem?_eq_getElem lt]
  dsimp only at happ
  rcases cases_def h with ⟨rfl,rfl⟩ | ⟨hd,rfl⟩
  · rw [occs_root,choice_occ] at happ
    exact absurd (show a ∈ [] from happ) (by simp)
  · rw [occs_level hd] at happ
    cases d with
    | zero =>
      rw [occs_zero] at happ
      exact absurd (show a ∈ [] from happ) (by simp)
    | succ f =>
      rw [body_occ] at happ
      have mem : a ∈ [(f+1,f,[],false,leaf),(f+1,f,[],false,leaf)] := happ
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
      subst a
      exact ⟨Nat.lt_succ_self _,hd,rfl⟩

theorem scope (n : Nat) : Scoped (program n) (annotations n) := by
  refine ⟨names n,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨lt,le,-⟩ := applications n a ha
    rw [length]
    omega
  · intro a ha h
    rw [(applications n a ha).2.2] at h
    cases h
  · intro d D h
    rcases cases_def h with ⟨rfl,rfl⟩ | ⟨hd,rfl⟩
    · exact root_resolves n
    · simp [roots_level hd,level_resolves hd]
  · have desc : ∀ i j, Relation.TransGen ((program n).Applies (annotations n)) i j → j < i := by
      intro i j path
      induction path with
      | single h =>
        obtain ⟨a,ha,rfl,rfl⟩ := h
        exact (applications n a ha).1
      | tail _ h ih =>
        obtain ⟨a,ha,rfl,rfl⟩ := h
        exact lt_trans (applications n a ha).1 ih
    exact fun i h => (Nat.lt_irrefl i) (desc i i h)

theorem fallbacks (n : Nat) : ListsNeverMissing (program n) (annotations n) := by
  rintro k ⟨p,l,d,D,m,t,rfl,site,decl,found,-,ty,-,-⟩
  obtain ⟨mem,rfl⟩ := member_mem_label found
  rcases cases_def decl with ⟨rfl,rfl⟩ | ⟨hd,rfl⟩
  · simp only [root,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · cases ty
    · exact ⟨_,_,_,_,_,_,rfl,site,decl,found,rfl⟩
    · cases ty
  · obtain rfl := List.mem_singleton.mp mem
    cases ty

theorem setup (n : Nat) : Setup (context n) (annotations n) := by
  refine ⟨⟨⟨shape n,scope n,ranked n,typing n⟩,fallbacks n⟩,rfl,?_,?_,?_⟩ <;> simp [context]

theorem entry_exists (n : Nat) : ∃ es, TotalLaw (context n) es ∧ HasEntry es (place n) := by
  obtain ⟨es,h⟩ := (setup n).structural.total
  exact ⟨es,h,h.2.1 _ (.root ⟨root n,entry n,root_at n,by simp [root],rfl⟩)⟩

end Lemma.Ir.RowFork
