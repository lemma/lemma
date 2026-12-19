module
public import Proofs.Sites.U3SiteEdge
public import Specification.Ir.Answers

/-! Whether a request can supply a list depends on the last step to
its instance. Earlier steps only have to reach the parent definition. -/

@[expose] public section

namespace Lemma.Ir

variable {P : Program} {A : Annotations} {d l : Nat}

def Program.InputMember (P : Program) (A : Annotations) (d l : Nat) : Prop :=
  d = P.root ∨ ∃ parent, Hnf.SiteDef P A parent ∧
    ((∃ n o args, P.application A parent n = some (o, .apply d n args) ∧
      l ∉ args.map Prod.fst) ∨
    ∃ D r m, P.definitions[parent]? = some D ∧ D.member r = some m ∧ m.expr.IsGiven ∧
      (m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d)))

theorem Program.inputMember_iff :
    P.InputMember A d l ↔ ∃ p, (Evidence.ofPlan P A).site p = some d ∧
      ¬ (Evidence.ofPlan P A).Sealed p l := by
  have sites := Evidence.ofPlan_sitesRight P A
  constructor
  · rintro (rfl | ⟨parent,⟨p,hp⟩,ha | hr⟩)
    · exact ⟨[],(sites _ _).mpr .root,by simp [Evidence.Sealed]⟩
    · obtain ⟨n,o,args,app,free⟩ := ha
      refine ⟨_,(sites _ _).mpr (.app ((sites _ _).mp hp) ⟨o,app⟩),?_⟩
      rintro ⟨q,d',n',f',args',eq,hq,⟨o',app'⟩,mem⟩
      obtain ⟨rfl,last⟩ := List.append_inj eq (by simpa using congrArg List.length eq)
      cases last
      rw [hp] at hq
      cases hq
      change P.application A _ _ = _ at app'
      rw [app] at app'
      cases app'
      exact free mem
    · obtain ⟨D,r,m,hd,hm,hg,ht⟩ := hr
      refine ⟨_,(sites _ _).mpr (.row ((sites _ _).mp hp) hd hm hg ht (Nat.le_refl 1)),?_⟩
      rintro ⟨q,d',n',f',args',eq,_⟩
      have := congrArg List.getLast? eq
      simp at this
  · rintro ⟨p,hp,free⟩
    cases (sites _ _).mp hp with
    | root => exact .inl rfl
    | @app p parent n f args hs ha =>
      obtain ⟨o,app⟩ := ha
      have h := (sites _ _).mpr hs
      exact .inr ⟨parent,⟨p,h⟩,.inl ⟨n,o,args,app,fun mem =>
        free ⟨p,parent,n,d,args,rfl,h,⟨o,app⟩,mem⟩⟩⟩
    | @row p parent r f j D m hs hd hm hg ht _ =>
      exact .inr ⟨parent,⟨p,(sites _ _).mpr hs⟩,.inr ⟨D,r,m,hd,hm,hg,ht⟩⟩

/-- Only externally reachable list declarations need a fallback. -/
theorem listsNeverMissing_iff :
    ListsNeverMissing P A ↔
      ∀ d D, P.definitions[d]? = some D → ∀ l m, D.member l = some m →
        P.InputMember A d l → m.expr.IsGiven → m.ty.Suppliable →
        ∀ e, m.ty = .list e → ∃ x, m.expr = .given l (some x) := by
  constructor
  · intro lists d D hd l m hm accessible hg hs e ht
    obtain ⟨p,site,free⟩ := Program.inputMember_iff.mp accessible
    obtain ⟨q,r,d',D',m',x,eq,site',hd',hm',he⟩ :=
      lists _ ⟨p,l,d,D,m,e,rfl,site,hd,hm,hg,ht,hs,free⟩
    obtain ⟨rfl,last⟩ := List.append_inj eq (by simpa using congrArg List.length eq)
    cases last
    rw [site] at site'
    cases site'
    rw [hd] at hd'
    cases hd'
    rw [hm] at hm'
    cases hm'
    exact ⟨x,he⟩
  · rintro checked k ⟨p,l,d,D,m,e,rfl,site,hd,hm,hg,ht,hs,free⟩
    obtain ⟨x,hx⟩ := checked d D hd l m hm (Program.inputMember_iff.mpr ⟨p,site,free⟩) hg hs e ht
    exact ⟨p,l,d,D,m,x,rfl,site,hd,hm,hx⟩

end Lemma.Ir
