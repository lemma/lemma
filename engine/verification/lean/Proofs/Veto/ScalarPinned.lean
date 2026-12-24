module
public import Proofs.Veto.ScalarPartial
public import Proofs.QueryPinned
public import Proofs.Query.StableRowSelection

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

variable {c : Ctx} {D : Definition} {owner i : Nat} {n : MemberDecl}
  {A : Annotations} {x y : Expr} {b : Bool} {k : Key} {ty : Ty}

/-- A supplied Boolean forces the same decision at every reference,
even when the reference itself is absent from the current answer. -/
theorem pinned_name (setup : Setup c A) (guard : RootGuard c D i n)
    (given : c.req [.label i] = some (.bool b)) {o : Outcome}
    (out : MayOut (c.widening A) ⟨c.rootInstance.frame owner,.name i⟩ o) :
    o = .val (.bool b) := by
  obtain ⟨es,law⟩ := setup.structural.total
  obtain ⟨mem,label⟩ := member_mem_label guard.member
  have target : c.RootPlace (guardPlace c i) :=
    ⟨D,n,guard.definition,mem,by rw [label,guard.input]⟩
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root target)
  have memo := Memo.ofEntries_of_mem law.1.1 he
  rw [loc] at memo
  have classify := guard.result law rfl given
  rw [memo] at classify
  have result : e.outcome = .val (.bool b) := by
    cases ho : e.outcome with
    | violation => rw [ho] at classify; simp [GuardResult.classify] at classify; split at classify <;> contradiction
    | val v => rw [ho] at classify; cases v <;> simp [GuardResult.classify] at classify; subst_vars; rfl
  have final : ¬ e.outcome.HasPresent := by rw [result]; rintro ⟨_,bad,_⟩; cases bad
  have pin := pinned_total setup law he final
  rw [loc,result] at pin
  refine MayOut.eq_of (π := ⟨c.rootInstance.frame owner,.name i⟩)
    (by rintro ⟨_,bad,_⟩; cases bad) (by change 0 ∉ ([] : List Nat); simp) ?_ ?_ ?_ ?_ out rfl
  · intro M rs v step reads
    cases step with
    | step s =>
      cases s with
      | «name» d member h =>
        have defn : (c.widening A).ctx.prog.definitions[(c.rootInstance.frame owner).instance.definition]? =
            some D := guard.definition
        rw [defn] at d
        cases d
        rw [guard.member] at member
        cases member
        have actual := reads _ List.mem_cons_self _ h
        rw [guard.input] at actual
        exact pin _ actual
    | keys eq => simp at eq
  · rintro _ _ _ rfl h
    simp [Expr.picksFrom?] at h
  · intro l fb d m h; cases h
  · intro l z h; cases h

theorem supplied_arm (setup : Setup c A) (guard : RootGuard c D i n)
    (given : c.req [.label i] = some (.bool b))
    (src : SourceDemand c A ⟨c.rootInstance.frame owner,.choose x [(.name i,y)] ty⟩ k) :
    SourceDemand c A ⟨c.rootInstance.frame owner,if b then y else x⟩ k := by
  obtain ⟨Φ,j,path,rest⟩ := src
  rcases path.first_edge with eq | ⟨ρ,edge,tail⟩
  · cases eq
  have other : ρ ≠ ⟨c.rootInstance.frame owner,.name i⟩ := by
    rintro rfl
    obtain ⟨o,out,hp⟩ := tail.head
    rw [pinned_name setup guard given out] at hp
    obtain ⟨_,bad,_⟩ := hp
    cases bad
  suffices loc : ρ = ⟨c.rootInstance.frame owner,if b then y else x⟩ by
    subst ρ
    exact ⟨Φ,j,tail,rest⟩
  cases edge with
  | step step reads mem =>
    cases step with
    | step s =>
      cases s with
      | choose choice =>
        simp only [List.reverse_singleton] at choice
        cases choice with
        | isTrue check _ =>
          have eq := pinned_name setup guard given (reads _ List.mem_cons_self _ check)
          cases eq
          exact List.mem_singleton.mp ((List.mem_cons.mp mem).resolve_left other)
        | isFalse check next =>
          have eq := pinned_name setup guard given (reads _ List.mem_cons_self _ check)
          cases eq
          cases next
          exact List.mem_singleton.mp ((List.mem_cons.mp mem).resolve_left other)
        | other => exact (other (List.mem_singleton.mp mem)).elim
    | keys eq => simp at eq
  | listOf h | body h => simp [Expr.bodyOp?] at h
  | pick h => simp [Expr.picksFrom?] at h
  | keyElem h | keyPlace h => simp at h

end Lemma.Ir.ScalarRoutes
