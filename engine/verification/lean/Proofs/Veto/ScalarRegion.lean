module
public import Proofs.Veto.ScalarWitness

/-! A structural fragment for one repeated Boolean and arbitrarily
many independent choices. Paths describe successful witnesses in the
proof only. The decision procedure never constructs these sets. -/

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

abbrev Paths := Set (List Nat)

/-- Fix the repeated input for this region. Independent guards can occur
under either decision. At a strict node the two witnesses must be compatible:
only the fixed input may be shared across the two children. GuardedTree
leaves can use any shared labels under a common assignment. -/
inductive Region (c : Ctx) (D : Definition) (l : Nat) (b : Bool) :
    Expr → Set Value → Paths → Prop where
  | fixed {a : Nat → ReqVal} {x xs v} (assigned : a l = .bool b)
      (tree : GuardedTree c D l b a x xs v) : Region c D l b x {v} {xs}
  | failed {x} (blocked : GuardedFailure D l b x) : Region c D l b x ∅ ∅
  | probe {x xs} (tree : InspectionTree D x xs) :
      Region c D l b (.isVeto x) {v | ∃ d, v = .bool d} {xs}
  | reference {i n r paths} (member : D.member i = some n)
      (child : Region c D l b n.expr r paths) : Region c D l b (.name i) r paths
  | repeated {x y ty r paths}
      (selected : Region c D l b (if b then y else x) r paths) :
      Region c D l b (.choose x [(.name l,y)] ty) r (List.cons l '' paths)
  | fork {i n x y ty r s left right} (guard : RootGuard c D i n) (fresh : i ≠ l)
      (independent : ∀ xs ∈ left ∪ right, i ∉ xs)
      (no : Region c D l b x r left) (yes : Region c D l b y s right) :
      Region c D l b (.choose x [(.name i,y)] ty) (r ∪ s) (List.cons i '' (left ∪ right))
  | binary {op : Op} {x y r s left right} {u : Set Value}
      (lhs : Region c D l b x r left) (rhs : Region c D l b y s right)
      (separate : ∀ xs ∈ left, ∀ ys ∈ right, ∀ i ∈ xs, i ∈ ys → i = l)
      (total : ∀ p ∈ r, ∀ q ∈ s, ∃ z ∈ u, op.apply c.δ [p,q] = some (.ok z)) :
      Region c D l b (.prim op [x,y]) u {zs | ∃ xs ∈ left, ∃ ys ∈ right, xs ++ ys = zs}

variable {c : Ctx} {D : Definition} {l i owner : Nat} {m : MemberDecl}
  {A : Annotations} {x : Expr} {b : Bool} {r : Set Value} {paths : Paths}
  {uses : List Nat} {k p : Key}

/-- Every path in the structural description has a single, consistent
assignment. The merge only has to check names that both children use. -/
theorem Region.realizes (region : Region c D l b x r paths)
    (root : RootGuard c D l m) (path : uses ∈ paths) :
    ∃ a : Nat → ReqVal, a l = .bool b ∧ Realizes c D x r uses a := by
  induction region generalizing uses with
  | fixed assigned tree =>
    cases Set.mem_singleton_iff.mp path
    exact ⟨_,assigned,.fixed root assigned tree⟩
  | failed => cases path
  | probe tree =>
    cases Set.mem_singleton_iff.mp path
    let a := fun i => if i = l then ReqVal.bool b else
      if (D.member i).map (·.ty) = some (.elem .boolean) then .bool true else .num 1
    exact ⟨a,by simp [a],.probe root.definition tree⟩
  | reference member _ ih =>
    obtain ⟨a,h,ok⟩ := ih path
    exact ⟨a,h,.reference root.definition member ok⟩
  | repeated _ ih =>
    obtain ⟨xs,mem,rfl⟩ := path
    obtain ⟨a,h,ok⟩ := ih mem
    exact ⟨a,h,.choice root h ok⟩
  | @fork i n x y ty r s left right guard fresh independent _ _ no yes =>
    obtain ⟨xs,mem,rfl⟩ := path
    have away := independent xs mem
    rcases mem with hx | hy
    · obtain ⟨a,h,ok⟩ := no hx
      let f := fun j => if j = i then ReqVal.bool false else a j
      refine ⟨f,by simp [f,Ne.symm fresh,h],.choice (b := false) guard (by simp [f]) ?_⟩
      exact ok.restrict (fun j hj => by simp [f,show j ≠ i by rintro rfl; exact away hj])
        Set.subset_union_left
    · obtain ⟨a,h,ok⟩ := yes hy
      let f := fun j => if j = i then ReqVal.bool true else a j
      refine ⟨f,by simp [f,Ne.symm fresh,h],.choice (b := true) guard (by simp [f]) ?_⟩
      exact ok.restrict (fun j hj => by simp [f,show j ≠ i by rintro rfl; exact away hj])
        Set.subset_union_right
  | binary _ _ separate total left right =>
    obtain ⟨xs,hx,ys,hy,rfl⟩ := path
    obtain ⟨a,ha,first⟩ := left hx
    obtain ⟨d,hd,second⟩ := right hy
    let f := fun j => if j ∈ xs then a j else d j
    refine ⟨f,by simp [f,ha,hd],.binary (first.restrict (fun j h => by simp [f,h]) (Set.Subset.refl _))
      (second.restrict ?_ (Set.Subset.refl _)) total⟩
    intro j h
    by_cases mem : j ∈ xs
    · have eq := separate xs hx ys hy j mem h
      rw [eq]
      simp [f,ha,hd]
    simp [f,mem]

/-- A label occurs among the inputs of a chosen successful path. -/
def Reads (xs : List Nat) (k : Key) : Prop := ∃ i ∈ xs, k = [.label i]

theorem Region.requires (region : Region c D l b x r paths)
    (root : RootGuard c D l m) (required : ∀ xs ∈ paths, Reads xs k) :
    SplitRequired c.empty A (guardPlace c l) (.decision b) ⟨c.rootInstance.frame owner,x⟩ k := by
  induction region generalizing owner with
  | fixed _ tree =>
    obtain ⟨i,hi,rfl⟩ := required _ rfl
    exact tree.required root hi
  | failed blocked => exact blocked.required root
  | probe tree =>
    obtain ⟨i,hi,rfl⟩ := required _ rfl
    exact .inspect (tree.required root.definition hi)
  | reference member _ ih => exact .name root.definition member (ih required)
  | repeated _ ih =>
    by_cases key : k = [.label l]
    · subst k
      exact .base (ForcesGuard.choice.required root)
    have all := fun xs h => required _ ⟨xs,h,rfl⟩
    refine .branch root.aligned ?_ ?_
    all_goals
      intro decision
      cases decision
      apply ih
      intro xs hx
      obtain ⟨i,hi,eq⟩ := all xs hx
      exact ⟨i,(List.mem_cons.mp hi).resolve_left (fun h => key (h ▸ eq)),eq⟩
  | @fork i n x y ty r s left right guard _ _ _ _ no yes =>
    by_cases key : k = [.label i]
    · subst k
      exact .base (ForcesGuard.choice.required guard)
    have all : ∀ xs ∈ left ∪ right, Reads xs k := by
      intro xs hx
      obtain ⟨j,hj,eq⟩ := required _ ⟨xs,hx,rfl⟩
      exact ⟨j,(List.mem_cons.mp hj).resolve_left (fun h => key (h ▸ eq)),eq⟩
    exact .ways (yes (fun xs hx => all xs (.inr hx))) (no (fun xs hx => all xs (.inl hx)))
  | @binary op x y r s left right u _ _ _ _ lhs rhs =>
    by_cases all : ∀ xs ∈ left, Reads xs k
    · exact .strict (p := x) (by simp [Expr.strictParts]) (lhs all)
    obtain ⟨xs,hx,miss⟩ := not_forall.mp all |>.imp fun _ h => not_imp.mp h
    refine .strict (p := y) (by simp [Expr.strictParts]) (rhs ?_)
    intro ys hy
    obtain ⟨i,hi,eq⟩ := required _ ⟨xs,hx,ys,hy,rfl⟩
    exact ⟨i,(List.mem_append.mp hi).resolve_left (fun h => miss ⟨i,h,eq⟩),eq⟩

end Lemma.Ir.ScalarRoutes
