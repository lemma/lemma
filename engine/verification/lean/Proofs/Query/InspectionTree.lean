module
public import Specification.Ir.InspectionTree
public import Proofs.Query.GuardedInputs

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {D : Definition} {out i : Nat} {expr : Expr}
  {uses : List Nat} {A : Annotations} {k : Key} {ρ : Place}

theorem InspectionTree.inputs (tree : InspectionTree D expr uses) :
    ∀ j ∈ uses, RootInput D j := by
  induction tree with
  | literal => simp
  | input member data scalar =>
    rintro j hj
    cases List.mem_singleton.mp hj
    exact ⟨_,member,data,by rcases scalar with h | h <;> rw [h] <;> trivial⟩
  | reference _ _ ih | probe _ ih => exact ih
  | primitive _ ih | stated _ ih =>
    intro j hj
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hj
    exact ih a ha j mem

theorem InspectionTree.required (tree : InspectionTree D expr uses)
    (definition : c.prog.definitions[c.prog.root]? = some D) (used : i ∈ uses) :
    InspectionRequired c.prog ⟨c.rootInstance.frame out,expr⟩ [.label i] := by
  induction tree generalizing out with
  | literal => cases used
  | input => cases List.mem_singleton.mp used; exact .given rfl
  | reference member _ ih => exact .name definition member (ih used)
  | probe _ ih => exact .inspect (ih used)
  | primitive _ ih =>
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp used
    exact .strict (x := a) ha (ih a ha mem)
  | stated _ ih =>
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp used
    exact .stated ha (ih a ha mem)

theorem scalar_input_leaf {Φ : Frame} {l : Nat} {m : MemberDecl}
    (free : Φ.instance.argument l = none)
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) (scalar : m.ty = .elem .boolean ∨ m.ty = .elem .number)
    (read : MayRead' (c.widening A) ⟨Φ,.given l none⟩ ρ) : False := by
  change (c.widening A).ctx.prog.definitions[Φ.instance.definition]? = some D at definition
  have noUnit : ∀ rv f, Shape c Φ.instance.definition l m.ty rv → rv.Names f → False := by
    rcases scalar with h | h <;> rw [h] <;> intro rv f shape names <;> cases shape <;> cases names
  change MayRead' _ ⟨Φ,_⟩ _ at read
  cases read with
  | step step _ mem =>
    cases step with
    | step s =>
      cases s with
      | givenBound bound => rw [free] at bound; cases bound
      | givenSupplied _ d hm _ supplied =>
        rw [definition] at d
        cases d
        rw [member] at hm
        cases hm
        rcases scalar with h | h <;> rw [h] at supplied <;> cases supplied <;> cases mem
      | givenPresent => cases mem
    | supplied => cases mem
    | openReads _ d hm _ shape names =>
      rw [definition] at d
      cases d
      rw [member] at hm
      cases hm
      exact noUnit _ _ shape names
    | keys eq => simp at eq
  | listOf h | body h => simp [Expr.bodyOp?] at h
  | pick h => simp [Expr.picksFrom?] at h
  | keyElem h | keyPlace h => simp at h
  | supplied _ d hm _ shape names =>
    rw [definition] at d
    cases d
    rw [member] at hm
    cases hm
    exact noUnit _ _ shape names

private theorem InspectionTree.read (tree : InspectionTree D expr uses)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (read : MayRead' (c.widening A) ⟨c.rootInstance.frame out,expr⟩ ρ) :
    ∃ owner labels, ρ.frame = c.rootInstance.frame owner ∧
      InspectionTree D ρ.expr labels ∧ labels ⊆ uses := by
  cases tree
  case input member data scalar => exact (scalar_input_leaf rfl definition member scalar read).elim
  case' reference member child => have named := member; have subtree := child
  case' probe child => have subtree := child
  case' primitive children => have args := children
  case' stated children => have args := children
  all_goals
    cases read with
    | step step _ mem =>
      cases step with
      | keys eq => simp at eq
      | step s =>
        cases s
        first
        | cases mem
          done
        | obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
          exact ⟨out,_,rfl,args a ha,fun _ h => List.mem_flatMap.mpr ⟨a,ha,h⟩⟩
        | cases List.mem_singleton.mp mem
          exact ⟨out,_,rfl,subtree,fun _ h => h⟩
        | rename_i d hm defined lookup
          change c.prog.definitions[c.prog.root]? = _ at d
          rw [definition] at d
          cases d
          rw [named] at hm
          cases hm
          cases List.mem_singleton.mp mem
          exact ⟨_,_,rfl,subtree,fun _ h => h⟩
    | listOf h | body h => simp [Expr.bodyOp?] at h
    | pick h => simp [Expr.picksFrom?] at h
    | keyElem h | keyPlace h => simp at h

theorem InspectionTree.source (tree : InspectionTree D expr uses)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (source : SourceDemand c A ⟨c.rootInstance.frame out,expr⟩ k) :
    ∃ i ∈ uses, k = [.label i] := by
  obtain ⟨Φ,l,pend,_,matched,_⟩ := source
  have invariant : ∀ ρ, Pending (c.widening A) ⟨c.rootInstance.frame out,expr⟩ ρ →
      ∃ owner labels, ρ.frame = c.rootInstance.frame owner ∧
        InspectionTree D ρ.expr labels ∧ labels ⊆ uses := by
    intro ρ reached
    induction reached with
    | here => exact ⟨out,uses,rfl,tree,fun _ h => h⟩
    | @read prev next _ edge _ ih =>
      obtain ⟨owner,labels,loc,child,sub⟩ := ih
      rcases prev with ⟨frame,x⟩
      change frame = _ at loc
      subst frame
      obtain ⟨o,us,eq,derived,smaller⟩ := child.read definition edge
      exact ⟨o,us,eq,derived,fun _ h => sub (smaller h)⟩
  obtain ⟨owner,labels,loc,child,sub⟩ := invariant _ pend
  change Φ = _ at loc
  subst Φ
  change InspectionTree D (.given l none) labels at child
  cases child
  exact ⟨l,sub List.mem_cons_self,Key.eq_of_matches
    (by change Segment.position 0 ∉ ([.label l] : Key); simp) matched⟩

end Lemma.Ir
