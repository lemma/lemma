module
public import Proofs.Veto.ScalarPartialCalls

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

/-- After fixing a Boolean, follow arbitrarily many tests of the same
input and any number of references to reach an inspection. The ignored
arms require no certificate. The inspected expression may have strict
operations that fail for some values, or a stated violation. -/
inductive ProbePath (D : Definition) (l : Nat) (b : Bool) : Expr → List Nat → Prop where
  | probe {x xs} (tree : InspectionTree D x xs) : ProbePath D l b (.isVeto x) xs
  | reference {i n xs} (member : D.member i = some n)
      (child : ProbePath D l b n.expr xs) : ProbePath D l b (.name i) xs
  | test {x y ty xs} (child : ProbePath D l b (if b then y else x) xs) :
      ProbePath D l b (.choose x [(.name l,y)] ty) (l :: xs)

variable {c : Ctx} {D : Definition} {owner l : Nat} {m : MemberDecl}
  {A : Annotations} {x : Expr} {b : Bool} {uses : List Nat} {k : Key}
  {guards : Set Place}

private abbrev booleans : Set Value := {v | ∃ d, v = .bool d}

theorem ProbePath.region (path : ProbePath D l b x uses) :
    Region c D l b x {v | ∃ d, v = .bool d} {uses} := by
  induction path with
  | probe tree => exact .probe tree
  | reference member _ ih => exact .reference member ih
  | test _ ih =>
    rw [← Set.image_singleton (f := List.cons l)]
    exact .repeated ih

theorem ProbePath.support_when (path : ProbePath D l b x uses)
    (root : RootGuard c D l m) (available : c.req [.label l] = none ∨ c.req [.label l] = some (.bool b))
    (read : Reads uses k) : Supported c D x k := by
  let assign := fun i => (c.req [.label i]).getD (.bool b)
  have assigned : assign l = .bool b := by
    rcases available with h | h <;> simp [assign,h]
  have agree : Compatible c assign uses := by
    intro i hi
    cases h : c.req [.label i] <;> simp [assign,h]
  refine ⟨assign,booleans,uses,?_,agree,read⟩
  clear agree read
  induction path with
  | probe tree => exact .probe tree
  | reference member _ ih => exact .reference member ih
  | test _ ih => exact .choice root assigned ih

theorem ProbePath.support (path : ProbePath D l b x uses)
    (root : RootGuard c D l m) (supplied : c.req [.label l] = some (.bool b))
    (read : Reads uses k) : Supported c D x k :=
  path.support_when root (.inr supplied) read

theorem ProbePath.remaining (path : ProbePath D l b x uses)
    (root : RootGuard c D l m) (supplied : c.req [.label l] = some (.bool b)) :
    ∃ r, Remaining c D x r ∧ ∀ k ∈ r, Reads uses k := by
  induction path with
  | probe tree => exact ⟨_,.strict (.probe tree),fun _ h => h⟩
  | reference member _ ih =>
    obtain ⟨r,h,reads⟩ := ih
    exact ⟨r,.reference member h,reads⟩
  | test _ ih =>
    obtain ⟨r,h,reads⟩ := ih
    refine ⟨r,.supplied root supplied h,?_⟩
    intro k hk
    obtain ⟨i,hi,eq⟩ := reads k hk
    exact ⟨i,List.mem_cons_of_mem _ hi,eq⟩

/-- Exact relevance at any partial request with the guard supplied.
Unlike necessity, it uses just one of the two decisions. No conditions
are imposed on the values supplied for the operands of an inspection. -/
theorem supplied_probes {labels : Bool → List Nat}
    (empty : Setup c.empty A) (setup : Setup c A)
    (root : RootGuard c D l m) (supplied : c.req [.label l] = some (.bool b))
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (paths : ∀ d, ProbePath D l d x (labels d))
    (active : guardPlace c l ∈ guards) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame owner,x⟩
    let used := c.req k = none ∧ Reads (labels b) k
    let required := ∀ d, Reads (labels d) k
    (PathDemand c A π guards k ↔ used) ∧
    (SemanticNeeded c A π k ↔ used) ∧
    (RefinedMust c A π guards k ↔ required) ∧
    (SemanticMust c A π k ↔ required) ∧
    (SemanticNeeded c.empty A π k ↔ ∃ d, Reads (labels d) k) := by
  intro π used required
  let routes : Bool → Paths := fun d => {labels d}
  have regions : ∀ d, Region c D l d x booleans (routes d) := fun d => (paths d).region
  obtain ⟨r,residual,reads⟩ := (paths b).remaining root supplied
  have bound : Bounded c routes r := .inr fun j h => ⟨b,_,rfl,reads j h⟩
  have cover : Covered c D x routes r :=
    fun j h => (paths b).support root supplied (reads j h.2.1)
  obtain ⟨path,_,_,must,needed,all⟩ :=
    partial_inputs empty setup bound root target regions residual cover active k
  have relevant : SemanticNeeded c A π k ↔ used := by
    refine ⟨fun h => ⟨(needed.mp h).1,reads k (needed.mp h).2.1⟩,?_⟩
    exact fun h => ((paths b).support root supplied h.2).relevant setup root.definition target h.1
  have necessary : SemanticMust c A π k ↔ required := by simpa [routes,required] using all
  refine ⟨path.trans relevant,relevant,must.trans necessary,necessary,?_⟩
  simpa [routes] using (exact_inputs empty root target regions active k).2.2.2.2.1

/-- Deleting the supplied keys from empty-input relevance is unsound.
A label used only by the opposite arm is still missing, yet irrelevant. -/
theorem unchosen_probe {labels : Bool → List Nat}
    (empty : Setup c.empty A) (setup : Setup c A)
    (root : RootGuard c D l m) (supplied : c.req [.label l] = some (.bool b))
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (paths : ∀ d, ProbePath D l d x (labels d))
    (absent : c.req k = none) (other : Reads (labels (!b)) k) (unused : ¬ Reads (labels b) k) :
    let π : Place := ⟨c.rootInstance.frame owner,x⟩
    (SemanticNeeded c.empty A π k ∧ c.req k = none) ∧ ¬ SemanticNeeded c A π k := by
  have eq := supplied_probes empty setup root supplied target paths
    (guards := {guardPlace c l}) rfl k
  exact ⟨⟨eq.2.2.2.2.mpr ⟨_,other⟩,absent⟩,fun h => unused (eq.2.1.mp h).2⟩

end Lemma.Ir.ScalarRoutes
