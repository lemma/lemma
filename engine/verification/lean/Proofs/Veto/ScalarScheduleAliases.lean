module
public import Proofs.Veto.ScalarScheduleExact

@[expose] public section

namespace Lemma.Ir.ScalarSchedule

open ScalarRoutes QueryDepthW.Rank

/-- Chains of named rules terminating at the same Boolean input.
Each test may use a different spelling and have a different owner. -/
inductive Alias (D : Definition) (l : Nat) : Expr → Prop where
  | direct : Alias D l (.name l)
  | reference {i m} (member : D.member i = some m)
      (child : Alias D l m.expr) : Alias D l (.name i)

/-- Ordinary scalar regions can be nested under any number of further
choices testing aliases of their distinguished input. Only the arm
matching the fixed decision requires a certificate. -/
inductive Aliased (c : Ctx) (D : Definition) (l : Nat) (b : Bool) :
    Expr → Set Value → Paths → Prop where
  | scalar {x r paths} (region : Region c D l b x r paths) : Aliased c D l b x r paths
  | reference {i m r paths} (member : D.member i = some m)
      (child : Aliased c D l b m.expr r paths) : Aliased c D l b (.name i) r paths
  | choice {test x y ty r paths} (spelling : Alias D l test)
      (child : Aliased c D l b (if b then y else x) r paths) :
      Aliased c D l b (.choose x [(test,y)] ty) r (List.cons l '' paths)

variable {c t : Ctx} {A : Annotations} {D : Definition} {m : MemberDecl}
  {l owner : Nat} {b : Bool} {test x y : Expr} {ty : Ty} {k : Key}
  {r : Set Value} {paths : Paths} {a : Nat → ReqVal} {xs : List Nat}

theorem Alias.aligned (spelling : Alias D l test) (root : RootGuard c D l m) :
    ConditionAt c.prog (guardPlace c l) ⟨c.rootInstance.frame owner,test⟩ := by
  induction spelling generalizing owner with
  | direct => exact root.aligned
  | reference member _ ih => exact .name root.definition member ih

theorem Alias.required (spelling : Alias D l test) (root : RootGuard c D l m) :
    RequiredByForm c A ⟨c.rootInstance.frame owner,test⟩ [.label l] := by
  induction spelling generalizing owner with
  | direct =>
    refine .name root.definition root.member ?_
    rw [root.input]
    exact .given rfl (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path])
  | reference member _ ih => exact .name root.definition member ih

private theorem Alias.provided (spelling : Alias D l test) (root : RootGuard c D l m)
    (assigned : a l = .bool b) : Realizes c D test {.bool b} [l] a := by
  induction spelling with
  | direct => exact .fixed root assigned (.boolean root.member root.input root.boolean assigned)
  | reference member _ ih => exact .reference root.definition member ih

private theorem alias_choice (spelling : Alias D l test) (root : RootGuard c D l m)
    (assigned : a l = .bool b) (route : Realizes c D (if b then y else x) r xs a) :
    Realizes c D (.choose x [(test,y)] ty) r (l :: xs) a := by
  have check := spelling.provided root assigned
  have selected : ∀ {t A es owner o}, Setup t A → TotalLaw t es → t.prog = c.prog →
      t.req [.label l] = some (a l) →
      Memo.ofEntries es ⟨t.rootInstance.frame owner,.choose x [(test,y)] ty⟩ = some o →
      Memo.ofEntries es ⟨t.rootInstance.frame owner,if b then y else x⟩ = some o := by
    intro t A es owner o valid law prog provided read
    have result : ∀ u, Memo.ofEntries es ⟨t.rootInstance.frame owner,test⟩ = some u →
        u = .val (.bool b) := by
      intro u hit
      have forwarded := (show ConditionAt t.prog (guardPlace c l)
        ⟨t.rootInstance.frame owner,test⟩ from by
          simpa only [Ctx.rootInstance,prog] using spelling.aligned (owner := owner) root).read law.1 hit
      have decision := root.result law prog (provided.trans (congrArg some assigned))
      rw [forwarded] at decision
      cases u with
      | violation => simp [GuardResult.classify] at decision; split at decision <;> contradiction
      | val v => cases v <;> simp [GuardResult.classify] at decision; subst_vars; rfl
    obtain ⟨_,step⟩ := memo_step law read
    cases step with
    | choose h =>
      rw [List.reverse_singleton] at h
      cases h with
      | isTrue cond arm => cases result _ cond; exact arm
      | isFalse cond rest =>
        cases result _ cond
        cases rest with
        | default arm => exact arm
      | other cond no => exact (no _ (result _ cond)).elim
  constructor
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · exact check.legal _ List.mem_cons_self
    · exact route.legal j mem
  · intro t A es owner o valid law prog prec supplied read
    exact route.full valid law prog prec (fun j hj => supplied j (List.mem_cons_of_mem _ hj))
      (selected valid law prog (supplied l List.mem_cons_self) read)
  · intro t A es owner o j valid law prog absent used others read
    by_cases same : l = j
    · subst j
      obtain ⟨_,step⟩ := memo_step law read
      cases step with
      | choose h =>
        rw [List.reverse_singleton] at h
        cases h with
        | isTrue cond _ | isFalse cond _ =>
          obtain ⟨_,bad,_⟩ := check.missing valid law prog absent List.mem_cons_self (by simp) cond
          cases bad
        | other cond _ => exact check.missing valid law prog absent List.mem_cons_self (by simp) cond
    exact route.missing valid law prog absent ((List.mem_cons.mp used).resolve_left (Ne.symm same))
      (fun i hi => others i (List.mem_cons_of_mem _ hi))
      (selected valid law prog (others l List.mem_cons_self same) read)

theorem Aliased.witness (syntaxTree : Aliased c D l b x r paths)
    (root : RootGuard c D l m) (path : xs ∈ paths) :
    ∃ assign : Nat → ReqVal, assign l = .bool b ∧ Realizes c D x r xs assign := by
  induction syntaxTree generalizing xs with
  | scalar region => exact region.realizes root path
  | reference member _ ih =>
    obtain ⟨f,assigned,route⟩ := ih path
    exact ⟨f,assigned,.reference root.definition member route⟩
  | choice spelling _ ih =>
    obtain ⟨ys,mem,rfl⟩ := path
    obtain ⟨f,assigned,route⟩ := ih mem
    exact ⟨f,assigned,alias_choice spelling root assigned route⟩

theorem Aliased.requires (syntaxTree : Aliased c D l b x r paths)
    (root : RootGuard c D l m) (required : ∀ xs ∈ paths, Reads xs k) :
    SplitRequired c A (guardPlace c l) (.decision b) ⟨c.rootInstance.frame owner,x⟩ k := by
  induction syntaxTree generalizing owner with
  | scalar region => exact SplitRequired.accepting.mp (region.requires root required)
  | reference member _ ih => exact .name root.definition member (ih required)
  | choice spelling _ ih =>
    by_cases key : k = [.label l]
    · subst k
      exact .base (.choose (.cond (spelling.required root)))
    refine .branch (spelling.aligned root) ?_ ?_
    all_goals
      intro decision
      cases decision
      apply ih
      intro xs hx
      obtain ⟨i,hi,eq⟩ := required _ ⟨xs,hx,rfl⟩
      exact ⟨i,(List.mem_cons.mp hi).resolve_left (fun h => key (h ▸ eq)),eq⟩

open PatternWitness.Work

variable {es : List Entry} {d : Execution.Conditions.Region c}
  {guards : List Place} {base : Place → Bool}

/-- A structural certificate for scalar paths and named aliases suffices for global necessity on any accepted partial input.
The distinguished guard need not be scheduled if it occurs only once. -/
theorem aliased_mandatory [DecidableEq Place] {D : Definition} {m : MemberDecl}
    {l owner : Nat} {x : Expr} {ranges : Bool → Set Value} {routes : Bool → ScalarRoutes.Paths}
    (setup : Setup c c.ann) (law : TotalLaw c es) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ b, Aliased c D l b x (ranges b) (routes b))
    (inside : d.active ⟨c.rootInstance.frame owner,x⟩)
    (required : ∀ q, HasEntry es q → (base q = true ↔ d.seed q k))
    (cover : ∀ g, Repeated d es g → Terminal c.prog g → g ∈ guards) :
    let π : Place := ⟨c.rootInstance.frame owner,x⟩
    (mandatory c.prog es base π guards = true ↔ SemanticRequired c c.ann π k) ∧
    (SemanticRequired c c.ann π k ↔ ∀ b xs, xs ∈ routes b → ScalarRoutes.Reads xs k) := by
  intro π
  have entry := law.2.1 π (.root target)
  have empty := EmptyQuery.setup setup.planned setup.ann
  have answer := mandatory_complete setup law inside entry required cover
  have necessary : SemanticRequired c c.ann π k → ∀ b xs, xs ∈ routes b → Reads xs k := by
    intro req decision labels path
    obtain ⟨assign,_,route⟩ := (regions decision).witness root path
    obtain ⟨w,valid,ext,given,keys⟩ := supply_inputs empty root.definition route.legal assign
    exact keys k (req w (route.success target valid ext given))
  have split : (∀ b xs, xs ∈ routes b → Reads xs k) → RefinedRequired c c.ann π Set.univ k :=
    fun all => RefinedRequired.decisions.mpr (.inr ⟨_,Set.mem_insert_of_mem _ (Set.mem_univ _),
      (regions false).requires root (all false),(regions true).requires root (all true)⟩)
  have sound := (conditional_bounds (π := π) (k := k) setup Set.univ).2.2.2
  exact ⟨answer.trans ⟨sound,split ∘ necessary⟩,⟨necessary,sound ∘ split⟩⟩

/-- A semantic description of the successful paths in the scalar
fragment suffices for global necessity on any accepted partial input.
The distinguished guard need not be scheduled if it occurs only once. -/
theorem scalar_mandatory [DecidableEq Place] {D : Definition} {m : MemberDecl}
    {l owner : Nat} {x : Expr} {ranges : Bool → Set Value} {routes : Bool → ScalarRoutes.Paths}
    (setup : Setup c c.ann) (law : TotalLaw c es) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ b, ScalarRoutes.Region c D l b x (ranges b) (routes b))
    (inside : d.active ⟨c.rootInstance.frame owner,x⟩)
    (required : ∀ q, HasEntry es q → (base q = true ↔ d.seed q k))
    (cover : ∀ g, Repeated d es g → Terminal c.prog g → g ∈ guards) :
    let π : Place := ⟨c.rootInstance.frame owner,x⟩
    (mandatory c.prog es base π guards = true ↔ SemanticRequired c c.ann π k) ∧
    (SemanticRequired c c.ann π k ↔ ∀ b xs, xs ∈ routes b → ScalarRoutes.Reads xs k) := by
  exact aliased_mandatory setup law root target (fun b => .scalar (regions b)) inside required cover

end Lemma.Ir.ScalarSchedule
