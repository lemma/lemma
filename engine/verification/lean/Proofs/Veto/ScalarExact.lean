module
public import Proofs.Veto.ScalarSelection

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

variable {c t : Ctx} {D : Definition} {l owner : Nat} {m : MemberDecl}
  {A : Annotations} {x : Expr} {b : Bool} {r : Set Value} {paths : Paths}
  {uses : List Nat} {a : Nat → ReqVal} {k : Key} {guards : Set Place}

private theorem read_target {es : List Entry} (law : TotalLaw t es)
    (prog : t.prog = c.prog) (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩) :
    ∃ e ∈ es, e.place = ⟨c.rootInstance.frame owner,x⟩ ∧
      Memo.ofEntries es ⟨t.rootInstance.frame owner,x⟩ = some e.outcome := by
  have here : t.RootPlace ⟨c.rootInstance.frame owner,x⟩ := by
    simpa only [Ctx.RootPlace,Ctx.rootInstance,prog] using target
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root here)
  have memo := Memo.ofEntries_of_mem law.1.1 he
  rw [loc] at memo
  exact ⟨e,he,loc,by simpa only [Ctx.rootInstance,prog] using memo⟩

theorem Realizes.success (route : Realizes c D x r uses a)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (valid : Setup t A) (ext : Extends c.empty t)
    (given : ∀ i ∈ uses, t.req [.label i] = some (a i)) :
    SuccessfulInput c.empty A ⟨c.rootInstance.frame owner,x⟩ t := by
  obtain ⟨entries,law⟩ := valid.structural.total
  obtain ⟨e,he,loc,read⟩ := read_target law ext.1 target
  obtain ⟨v,_,eq⟩ := route.full valid law ext.1 ext.2.1 given read
  exact ⟨valid,ext.1,ext.2.1,ext.2.2.1,entries,law,e,he,loc,v,eq⟩

/-- Supply precisely the selected inputs except one. Adding the final
input enables the value. Every intermediate request which omits it still
reports that coordinate, independently of any unselected branch. -/
theorem Realizes.relevant (route : Realizes c D x r uses a)
    (setup : Setup c.empty A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (used : Reads uses k) : SemanticOpen c.empty A ⟨c.rootInstance.frame owner,x⟩ k := by
  obtain ⟨j,hj,rfl⟩ := used
  obtain ⟨w,valid,ext,values,keys⟩ := supply_inputs (uses := uses.filter fun i => i != j)
    setup definition (fun i hi => route.legal i (List.mem_filter.mp hi).1) a
  have given : ∀ i ∈ uses, i ≠ j → w.req [.label i] = some (a i) :=
    fun i hi ne => values i (List.mem_filter.mpr ⟨hi,by simp [ne]⟩)
  have missing : w.req [.label j] = none := by
    by_contra present
    obtain ⟨i,hi,eq⟩ := keys _ present
    cases eq
    simpa using (List.mem_filter.mp hi).2
  obtain ⟨n,member,input,scalar⟩ := route.legal j hj
  obtain ⟨t,approved,later,provided,_⟩ := supply_root valid
    (by rw [ext.1]; exact definition) member input scalar missing (a j)
  have filled : ∀ i ∈ uses, t.req [.label i] = some (a i) := by
    intro i hi
    by_cases eq : i = j
    · exact eq.symm ▸ provided
    exact later.2.2.2.1 _ _ (given i hi eq)
  have success := route.success target approved (ext.trans later) filled
  obtain ⟨es,law⟩ := valid.structural.total
  obtain ⟨e,he,loc,read⟩ := read_target law ext.1 target
  refine ⟨w,es,ext,valid,law,missing,⟨e,he,loc,route.missing valid law ext.1 missing hj given read⟩,
    t,later,⟨approved,later.1,later.2.1,later.2.2.1,success.2.2.2.2⟩,?_⟩
  rintro u wu _ ⟨ok,_,_,_,entries,total,f,hf,pos,v,out⟩ absent
  have memo := Memo.ofEntries_of_mem total.1.1 hf
  have prog : u.prog = c.prog := (ext.trans wu).1
  have same : c.rootInstance = u.rootInstance := by unfold Ctx.rootInstance; rw [prog]
  rw [pos,same] at memo
  obtain ⟨_,bad,_⟩ := route.missing ok total prog absent hj
    (fun i hi ne => wu.2.2.2.1 _ _ (given i hi ne)) memo
  change f.outcome = .val v at out
  rw [out] at bad
  cases bad

/-- At empty input the relevance and necessity equalities hold together
for every key. An impossible decision has no paths. It contributes no
relevance and imposes no restriction on the universally required keys. -/
theorem exact_inputs {ranges : Bool → Set Value} {routes : Bool → Paths}
    (setup : Setup c.empty A) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d))
    (active : guardPlace c l ∈ guards) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame owner,x⟩
    (PathDemand c.empty A π guards k ↔ SemanticOpen c.empty A π k) ∧
    (RegionOpen c.empty A π guards k ↔ SemanticOpen c.empty A π k) ∧
    (RefinedOpen c.empty A π guards k ↔ SemanticOpen c.empty A π k) ∧
    (RefinedRequired c.empty A π guards k ↔ SemanticRequired c.empty A π k) ∧
    (SemanticOpen c.empty A π k ↔ ∃ d xs, xs ∈ routes d ∧ Reads xs k) ∧
    (SemanticRequired c.empty A π k ↔ ∀ d xs, xs ∈ routes d → Reads xs k) := by
  intro π
  have member := Set.mem_insert_of_mem π active
  have bounds := conditional_bounds (π := π) (k := k) setup guards
  have retained : PathDemand c.empty A π guards k → ∃ d xs, xs ∈ routes d ∧ Reads xs k := by
    rintro ⟨_,_,_,_,matched,_,_,keep⟩
    obtain ⟨d,pass⟩ := keep.2 (guardPlace c l) member
    exact ⟨d,(regions d).retained root matched pass⟩
  have relevant : (∃ d xs, xs ∈ routes d ∧ Reads xs k) → SemanticOpen c.empty A π k := by
    rintro ⟨d,xs,path,read⟩
    obtain ⟨_,_,route⟩ := (regions d).realizes root path
    exact route.relevant setup root.definition target read
  have needed := relevant ∘ retained
  have necessary : SemanticRequired c.empty A π k → ∀ d xs, xs ∈ routes d → Reads xs k := by
    intro required d xs path
    obtain ⟨assign,_,route⟩ := (regions d).realizes root path
    obtain ⟨w,valid,ext,given,keys⟩ := supply_inputs setup root.definition route.legal assign
    exact keys k (required w (route.success target valid ext given))
  have mandatory : (∀ d xs, xs ∈ routes d → Reads xs k) →
      RefinedRequired c.empty A π guards k := fun all =>
    RefinedRequired.decisions.mpr (.inr ⟨_,member,(regions false).requires root (all false),
      (regions true).requires root (all true)⟩)
  exact ⟨⟨needed,PathDemand.cover setup⟩,⟨fun h => needed h.path,RegionOpen.cover setup⟩,
    ⟨fun h => needed h.region.path,bounds.1⟩,⟨bounds.2.2.2,mandatory ∘ necessary⟩,
    ⟨fun h => retained (PathDemand.cover setup h),relevant⟩,⟨necessary,bounds.2.2.2 ∘ mandatory⟩⟩

end Lemma.Ir.ScalarRoutes
