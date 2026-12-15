module
public import Proofs.Query.RoomLedgerHelperLists
public import Proofs.Query.RoomLedgerSizeCost
public import Proofs.Query.RoomLedgerNodeCells
public import Proofs.QueryFiniteWorlds

/-! Charges of the six helpers at an ordinary producer. M reads the totals
memo at the lift of the original frame. Keys use the actual element relation
of the operand, including ready elements of its families. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RecordJoin Lemma.Ir.Record
  Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomCount Lemma.Link.QueryAStep

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {M : Memo}

noncomputable def givenCharge (w : World) (M : Memo) (p : Place) : Nat :=
  givenCells w (lenOf (M p)) p

noncomputable def elementCharge (M : Memo) (p : Place) : Nat :=
  2 * lenOf (M p)

noncomputable def keyCharge (w : World) (p : Place) : Nat :=
  match keyList? p.expr with
  | none => 0
  | some l =>
    if MayBePresent w ⟨p.frame,l⟩ then
      {q | KeySource w p q}.ncard
    else 0

def endCharge (p : Place) : Nat := if (endKind p.expr).isSome then 2 else 0

noncomputable def findCharge (M : Memo) (p : Place) : Nat :=
  if (findKind p.expr).isSome then 3 * operandLength M p.expr p.frame else 0

theorem given_charge (F : FamWorld w A L) (rows : RowsPinned w) (good : GoodP w A π)
    (pin : PinAt w A M π.frame π.frame) {C : ARep} {rds : List Place}
    (st : AStepSets w π C rds) (nd : (listsOf C).Nodup) :
    givenDr w C π ≤ givenCharge w M π := by
  obtain ⟨Φ,x⟩ := π
  cases x <;> try exact Nat.zero_le _
  rename_i l fb
  simp only [givenCharge,givenDr,givenCells]
  split
  · rename_i free
    apply Nat.add_le_add_left
    split
    · rename_i supplied
      obtain ⟨⟨n,req⟩,m,member,row⟩ := supplied
      obtain ⟨S,exactS,out,_⟩ := stepHyp_of_sets (family_unobserved F) st
      apply Nat.mul_le_mul_left
      apply keyed_pinned nd
      intro v mem
      obtain ⟨real,list,_⟩ := (listsOf_exact exactS).mp mem
      apply pin _ _ good (rows Φ l fb n m free req member row)
      rcases real with h | ⟨_,rigid⟩
      · exact out _ h
      · exact (rigid_not_listLike (rigid v rfl) list).elim
    · exact le_rfl
  · exact le_rfl

/-- The selected key places form a subset of the actual semantic reads.
Each read pays one member frame across all forcing thunks. -/
theorem key_charge (finite : finBranch w A) (good : GoodP w A π) :
    KeyDrLe w π (keyCharge w π) := by
  rintro l a kind rep top -
  have present := (AbsStep.rep_isTop rep).mp top
  have fin : {q | KeySource w π q}.Finite := by
    refine (finite _ good).1.subset ?_
    rintro q ⟨x,t,j,ps,form,elem,force,keys,mem⟩
    have same : keyList? π.expr = some x := by rcases form with eq | eq <;> rw [eq] <;> rfl
    have eq := Option.some.inj (same.symm.trans kind)
    subst x
    obtain ⟨o,possible,source⟩ := present
    exact .keyPlace form possible source elem force keys mem
  rw [keyCharge,kind]
  simp only [present,↓reduceIte]
  refine ⟨fin.toFinset.toList.map (fun q => RoomLedger.SObj.frame q.frame),?_,?_⟩
  · rw [List.length_map,Finset.length_toList,← Set.ncard_coe_finset,fin.coe_toFinset]
  · intro t ht j force ps keys q mem
    exact List.mem_map.mpr ⟨q,Finset.mem_toList.mpr (fin.mem_toFinset.mpr
      ⟨l,t,j,ps,keyList?_spec kind,(rep.elems t).mpr (.inl ht),force,keys,mem⟩),rfl⟩

theorem member_charge (w : World) (p : Place) : MemDrLe w p (nd w p) := by
  rintro e l a kind rep distinct
  obtain ⟨Φ,x⟩ := p
  cases x <;> simp only [projKind,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at kind
  obtain ⟨rfl,rfl⟩ := kind
  rw [nd_project distinct rep.insts]
  exact List.length_filter_le _ _

theorem end_charge (F : FamWorld w A L) (good : GoodP w A π)
    (pin : PinAt w A M π.frame π.frame) : EndDrLe w π (endCharge π) := by
  intro l first a kind rep distinct
  have picks : π.expr.picksFrom? = some l := by
    cases h : π.expr <;> simp [h,endKind] at kind <;> simp [Expr.picksFrom?,kind.1]
  have ok := (F.ranked.operand good (.inr (.inl picks))).1
  simp only [endCharge,kind,Option.isSome_some,↓reduceIte]
  rcases lists_at_memo (o := M ⟨π.frame,l⟩) distinct (fun v mem =>
    let h := (listsOf_rep rep).mp mem
    pin l _ ok h.2.2 h.1) with empty | ⟨v,one,-⟩
  · rw [empty]; exact Nat.zero_le _
  simp only [one,endS,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,endCost]
  split
  · exact Nat.zero_le _
  · exact elemCost_le _

theorem conditions_le (w : World) (π : Place) (c : Expr) (ts : List Thunk) (j : Nat) :
    condCount w π c ts j ≤ ts.length := by
  induction ts generalizing j with
  | nil => exact le_rfl
  | cons t ts ih =>
    have := ih (j+1)
    rw [condCount,List.length_cons]
    split <;> omega

theorem find_charge (F : FamWorld w A L) (good : GoodP w A π)
    (pin : PinAt w A M π.frame π.frame) : FindDrLe w π (findCharge M π) := by
  intro l c a kind rep distinct
  have eq : π.expr = .find l c := by
    cases h : π.expr <;> simp [h,findKind] at kind; simp [kind.1,kind.2]
  have ok := (F.ranked.operand good (l := l) (.inl (by rw [eq]; rfl))).1
  simp only [findCharge,kind,Option.isSome_some,↓reduceIte]
  rcases lists_at_memo (o := M ⟨π.frame,l⟩) distinct (fun v mem =>
    let h := (listsOf_rep rep).mp mem
    pin l _ ok h.2.2 h.1) with empty | ⟨v,one,val⟩
  · rw [empty]; exact Nat.zero_le _
  obtain ⟨ts,ht⟩ := ((listsOf_rep rep).mp (show v ∈ listsOf a.rep by simp [one])).2.1
  simp [one,findS,valEls,ht,operandLength,eq,Expr.parts,val,lenOf_asList ht]
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.add_le_add_right (elemCost_le v) 1) (conditions_le ..)

theorem producer_helpers (F : FamWorld w A L) (finite : finBranch w A) (rows : RowsPinned w)
    (good : GoodP w A π) (pin : PinAt w A M π.frame π.frame) :
    RunCost w (givenCharge w M) (elementCharge M) (keyCharge w) (nd w) endCharge (findCharge M) π := by
  refine ⟨fun _ _ => given_charge F rows good pin,?_,key_charge finite good,
    member_charge w π,end_charge F good pin,find_charge F good pin⟩
  intro CB h distinct
  apply Nat.mul_le_mul_left
  apply keyed_pinned distinct
  intro v mem
  have out := joined_list_pinned F h mem
  exact pin _ _ good out.2.2 out.1

noncomputable def producerDr (w : World) (M : Memo) (Cr Cost Ck Db : Place → Nat) :=
  entryDr w Cr Cost Ck Db (givenCharge w M) (elementCharge M) (keyCharge w)
    (nd w) endCharge (findCharge M)

end Lemma.Link.QueryTop
