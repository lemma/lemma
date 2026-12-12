module
public import Proofs.Query.RoomLedgerCompute
public import Proofs.Query.RoomCountTotAt

/-! A list stored at the end of the joins comes from the step at a pinned
place. The lifted totals memo therefore pays its length exactly once. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir.BoundProof Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.QueryWorld Lemma.Link.RoomCount

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {v : Value}

theorem top_forced_empty (R : Place → ARec) (ts : List Thunk) (p : AParts) :
    listsOf (joinForced R ts (.top p)) = [] := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    simp only [joinForced,List.foldl_cons]
    cases forceRep R t <;> apply ih

theorem joined_top_empty (R : Place → ARec) (ts : List Thunk) (C : ARep) :
    listsOf (joinForced R ts (ARep.join eqvV C topR)) = [] := by
  cases C <;> apply top_forced_empty

/-- A stored list excludes every rule that joins Top, including the body
of a changing list. Different rules may have recalled different tables. -/
theorem joined_list_pinned (F : FamWorld w A L) {CB : ARep} (h : ElemsRep w π CB)
    (mem : v ∈ listsOf CB) :
    MayOut w π (.val v) ∧ v.IsListLike ∧ ¬ MayBePresent w π := by
  obtain ⟨C,rds,CG,CE,CP,R3,R4,R5,st,given,elem,pick,body,_,hp,hb⟩ := h
  rw [listsOf_same body] at mem
  have b : v ∈ listsOf CP ∧ ∀ l y, π.expr.bodyOp? = some (l,y) → ¬ MayBePresent w ⟨π.frame,l⟩ := by
    unfold bodyRep at mem
    split at mem
    · rename_i l y eq
      split at mem
      · generalize (if π.expr = .product l y then _ else CP) = acc at mem
        cases acc <;> cases mem
      · rename_i nt
        refine ⟨mem,fun l' y' eq' present => ?_⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans eq'))
        exact nt ((AbsStep.rep_isTop (hb _ (by simp [bodyFin,eq]))).mpr present)
    · rename_i eq
      exact ⟨mem,fun l y eq' => by rw [eq] at eq'; cases eq'⟩
  obtain ⟨mp,closedB⟩ := b
  rw [listsOf_same pick] at mp
  have p : v ∈ listsOf CE ∧ ∀ l, π.expr.picksFrom? = some l → ¬ MayBePresent w ⟨π.frame,l⟩ := by
    unfold pickRep at mp
    split at mp
    · rename_i l eq
      split at mp
      · rw [joined_top_empty] at mp
        cases mp
      · rename_i nt
        refine ⟨mp,fun l' eq' present => ?_⟩
        obtain rfl := Option.some.inj (eq.symm.trans eq')
        exact nt ((AbsStep.rep_isTop (hp _ (by simp [pickFin,eq]))).mpr present)
    · rename_i eq
      exact ⟨mp,fun l eq' => by rw [eq] at eq'; cases eq'⟩
  obtain ⟨me,closedP⟩ := p
  rw [listsOf_same elem] at me
  have e : v ∈ listsOf CG ∧ ¬ π.IsElement := by
    unfold elementRep at me
    split at me
    · rename_i lp eq
      rw [ite_eq_left (elemList?_isElement eq),joined_top_empty] at me
      cases me
    · split at me
      · cases CG <;> cases me
      · exact ⟨me,by assumption⟩
  obtain ⟨mg,closedE⟩ := e
  rw [listsOf_same given] at mg
  unfold givenRep at mg
  split at mg
  · cases C <;> cases mg
  rename_i closedG
  obtain ⟨S,exactS,out,cover,_⟩ := stepHyp_of_sets (family_unobserved F) st
  have eq : ∀ o, RuleOut w S π o ↔ S o := by
    intro o
    refine ⟨?_,fun real => .inl (.inl (.inl (.inl real)))⟩
    rintro ((((real | ⟨l,fb,D,m,f,g,d,a,u,-⟩) | (⟨el,-⟩ | ⟨lp,t,slot,-⟩)) |
      ⟨l,pickAt,present,-⟩) | ⟨l,y,bodyAt,source⟩)
    · exact real
    · exact (closedG ⟨l,fb,D,m,f,g,d,a,u⟩).elim
    · exact (closedE el).elim
    · exact (closedE (elemList?_isElement slot)).elim
    · exact (closedP l pickAt present).elim
    · exact (closedB l y bodyAt (source.elim (fun h => F.changes _ h.1) (fun h => h.2.1))).elim
  exact (listsOf_exact (exact_congr (fun o =>
    ((mayOut_iff out cover o).trans (clo_congr eq o)).symm) exactS)).mp mg

/-- Membership in the same memo slot and physical uniqueness leave
either no list or a single list with that value. -/
theorem lists_at_memo {vs : List Value} {o : Option Outcome} (nd : vs.Nodup)
    (pin : ∀ v ∈ vs, o = some (.val v)) :
    vs = [] ∨ ∃ v, vs = [v] ∧ o = some (.val v) := by
  cases vs with
  | nil => exact .inl rfl
  | cons x xs =>
    have val := pin x List.mem_cons_self
    refine .inr ⟨x,?_,val⟩
    cases xs with
    | nil => rfl
    | cons y ys =>
      have eq := Outcome.val.inj (Option.some.inj (val.symm.trans (pin y (by simp))))
      exact ((List.nodup_cons.mp nd).1 (by simp [eq])).elim

theorem keyed_pinned {vs : List Value} {o : Option Outcome} (nd : vs.Nodup)
    (pin : ∀ v ∈ vs, o = some (.val v)) : keyedSum vs ≤ lenOf o := by
  rcases lists_at_memo nd pin with rfl | ⟨x,rfl,rfl⟩
  · exact Nat.zero_le _
  cases h : x.asList? <;> simpa [keyedSum,lenOf,valEls,h] using keyedLen_le x

end Lemma.Link.QueryTop
