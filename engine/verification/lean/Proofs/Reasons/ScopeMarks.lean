module
public import Proofs.Heap.Slots
public import Proofs.Reasons.ScopeQueue
public import Proofs.Plan.ScopeSlices

/-! The children of an evidence position form one contiguous group later in the queue.
The backwards traversal computes each group's verdict in place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

def ChildrenFit (node : Nd) : Prop :=
  ∀ c ∈ kidsB node, Ann.Fits c.2.1 c.1

def Marked (pos : plan.scope_reasons.AnnPos) (node : Nd) : Prop :=
  pos.children_fit = true ↔ ChildrenFit node

theorem node_fits (node : Nd) :
    Ann.Fits node.2.1 node.1 ↔ ChildrenFit node ∧ node.1.parts.length = node.2.1.parts.length := by
  rw [scopeA_fits_iff,children_fit node.1 node.2.2, and_comm, eq_comm]
  simp only [ChildrenFit,kidsB_eq_kidsOf,List.forall_mem_map]

theorem arities {rp ra P A} (hin : PlanInputs rp ra P A)
    {pos : plan.scope_reasons.AnnPos} {it : Nd × List Nat}
    (has : P.HasExpr it.1.1) (rep : PosRep rp ra pos it) :
    ∃ node n a, rp.exprs.nodes[pos.expr.val]? = some node ∧
      plan.occurrences.part_len node = ok n ∧ n.val = it.1.1.parts.length ∧
      plan.ann_parts_len ra pos.ann = ok a ∧ a.val = it.1.2.1.parts.length := by
  obtain ⟨node,get⟩ := Lemma.Link.ExprRep.node rep.1
  have parts := (ExprRep.parts_rep rep.1 get).length_eq
  have size := hasExpr_parts_le hin.2.2.2.2.1 has
  obtain ⟨v,count,view⟩ := operand_view node (by omega)
  obtain ⟨a,ann,na⟩ := AnnRefRep.parts_len rep.2.1
  refine ⟨node,v.len,a,get,count,?_,ann,na⟩
  rw [← parts,← view,ids,List.length_map,alloc.vec.Vec.len_val]

def MarksAfter (positions : List plan.scope_reasons.AnnPos) (L : List (Nd × List Nat))
    (start : Nat) : Prop :=
  ∀ i, start ≤ i → ∀ pos it, positions[i]? = some pos → L[i]? = some it → Marked pos it.1

theorem child_block {L : List (Nd × List Nat)} {root : Nd} (walk : BInv kidsB wB root L L.length)
    {i : Nat} {it : Nd × List Nat} (hit : L[i]? = some it) :
    ChildrenFit it.1 ↔ ∀ j, childStart kidsB L i ≤ j → j < childStart kidsB L (i+1) →
      ∀ child, L[j]? = some child → Ann.Fits child.1.2.1 child.1.1 := by
  obtain ⟨_,finish,block⟩ := walk.block hit
  constructor
  · intro fit j start stop child atChild
    let k := j - childStart kidsB L i
    have lt : k < (kidsB it.1).length := by unfold k; omega
    have atK := block k lt
    rw [show childStart kidsB L i + k = j by unfold k; omega,atChild] at atK
    obtain ⟨l,c,get,rfl⟩ := kidItems_mem kidsB it child (List.mem_of_getElem? atK.symm)
    exact fit c (List.mem_of_getElem? get)
  · intro fit c mem
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    exact fit _ (Nat.le_add_right _ k) (by omega) _ ((block k lt).trans (kidItems_getElem? _ _ _ _ get))

open HeapSpec Lemma.Proofs

def GroupFit (L : List (Nd × List Nat)) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → ∀ it, L[j]? = some it → Ann.Fits it.1.2.1 it.1.1

theorem group_fits_spec {rp ra P A} (hin : PlanInputs rp ra P A)
    {ps : Slice plan.scope_reasons.AnnPos} {L : List (Nd × List Nat)}
    (rep : List.Forall₂ (PosRep rp ra) ps.val L) (has : ∀ it ∈ L, P.HasExpr it.1.1)
    (lo hi : Usize) (bounds : lo.val ≤ hi.val) (room : hi.val ≤ L.length)
    (marks : MarksAfter ps.val L lo.val) :
    plan.scope_reasons.group_fits rp ra ps lo hi ⦃ r => r = true ↔ GroupFit L lo.val hi.val ⦄ := by
  unfold plan.scope_reasons.group_fits plan.scope_reasons.group_fits_loop
  apply loop.spec_decr_nat (measure := fun i : Usize => hi.val - i.val)
    (inv := fun i => lo.val ≤ i.val ∧ i.val ≤ hi.val ∧ GroupFit L lo.val i.val)
  · rintro i ⟨le,stop,previous⟩
    unfold plan.scope_reasons.group_fits_loop.body
    by_cases more : i < hi
    · have lt : i.val < L.length := by scalar_tac
      have atI := List.getElem?_eq_getElem lt
      obtain ⟨p,get,position⟩ := forall₂_getElem?' rep atI
      obtain ⟨node,n,a,atNode,count,hn,parts,ha⟩ := arities hin (has _ (List.getElem_mem lt)) position
      have mark := marks _ le _ _ get atI
      unfold Marked at mark
      have current : Ann.Fits L[i.val].1.2.1 L[i.val].1.1 ↔ p.children_fit = true ∧ n = a := by
        rw [node_fits,← mark,← hn,← ha]
        exact and_congr_right (fun _ => ⟨UScalar.eq_of_val_eq,congrArg UScalar.val⟩)
      have needed : GroupFit L lo.val hi.val → p.children_fit = true ∧ n = a :=
        fun all => current.mp (all i.val le (by scalar_tac) _ atI)
      simp only [more,ite_true,slice_index_ok get,bind_ok]
      by_cases good : p.children_fit = true
      · simp only [good,ite_true,vec_index_ok atNode,bind_ok,count,parts]
        by_cases eq : n = a
        · simp only [eq,bne_self_eq_false,Bool.false_eq_true,ite_false]
          step as ⟨k,hk⟩
          refine ⟨by scalar_tac,by scalar_tac,?_,by scalar_tac⟩
          intro j low high it hit
          by_cases before : j < i.val
          · exact previous _ low before _ hit
          · rw [show j = i.val by omega,atI] at hit
            cases hit
            exact current.mpr ⟨good,eq⟩
        · have bad : (n != a) = true := by simp; exact fun h => eq (UScalar.eq_of_val_eq h)
          simp only [bad,ite_true,spec_ok,Bool.false_eq_true,false_iff]
          exact fun all => eq (needed all).2
      · simp only [good,ite_false,spec_ok,Bool.false_eq_true,false_iff]
        exact fun all => good (needed all).1
    · have done : i.val = hi.val := by scalar_tac
      simp only [more,ite_false,spec_ok,true_iff]
      rwa [done] at previous
  · exact ⟨le_rfl,bounds,fun _ lo hi => by omega⟩

private theorem keep_rep {rp ra} {ps : List plan.scope_reasons.AnnPos} {L : List (Nd × List Nat)}
    (rep : List.Forall₂ (PosRep rp ra) ps L) {i : Nat} {p} (atP : ps[i]? = some p)
    (b : Bool) : List.Forall₂ (PosRep rp ra) (ps.set i {p with children_fit := b}) L := by
  rw [List.forall₂_iff_get]
  refine ⟨by rw [List.length_set,rep.length_eq],?_⟩
  intro j hj lt
  have inside : j < ps.length := by simpa using hj
  have old := forall₂_getElem rep inside lt
  simp only [List.get_eq_getElem,List.getElem_set]
  split
  · next eq =>
      subst j
      rw [List.getElem?_eq_getElem inside] at atP
      cases atP
      exact old
  · exact old

theorem mark_children_spec {rp ra P A} (hin : PlanInputs rp ra P A) {e : Expr} {a : Ann}
    (has : P.HasExpr e) {L : List (Nd × List Nat)}
    (walk : BInv kidsB wB (e,a,false) L L.length)
    {ps : alloc.vec.Vec plan.scope_reasons.AnnPos} (rep : List.Forall₂ (PosRep rp ra) ps.val L) :
    plan.scope_reasons.mark_children rp ra ps ⦃ r =>
      List.Forall₂ (PosRep rp ra) r.val L ∧ MarksAfter r.val L 0 ⦄ := by
  have valid : ∀ it ∈ L, P.HasExpr it.1.1 :=
    fun it mem => hasExpr_of_sub has (follow_sub _ _ _ (walk.sound it mem))
  unfold plan.scope_reasons.mark_children plan.scope_reasons.mark_children_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec plan.scope_reasons.AnnPos × Usize × Usize => q.2.2.val)
    (inv := fun q => List.Forall₂ (PosRep rp ra) q.1.val L ∧
      q.2.2.val ≤ L.length ∧ q.2.1.val ≤ L.length ∧
      q.2.1.val = childStart kidsB L q.2.2.val ∧ MarksAfter q.1.val L q.2.2.val)
  · rintro ⟨positions,stop,next⟩ ⟨rows,limit,room,cursor,marks⟩
    simp only at rows limit room cursor marks ⊢
    unfold plan.scope_reasons.mark_children_loop.body
    by_cases more : next > 0#usize
    · obtain ⟨i,sub,index⟩ := usize_sub_ok (x := next) (y := 1#usize) (by scalar_tac)
      have advance : i.val + 1 = next.val := by scalar_tac
      have inside : i.val < L.length := by omega
      have atI := List.getElem?_eq_getElem inside
      obtain ⟨p,get,position⟩ := forall₂_getElem?' rows atI
      obtain ⟨node,n,a,atNode,count,hn,parts,ha⟩ := arities hin (valid _ (List.getElem_mem inside)) position
      obtain ⟨later,size,_⟩ := walk.block atI
      rw [advance,← cursor,kidsB_eq_kidsOf,List.length_map,kidsOf_size,← hn,← ha] at size
      obtain ⟨k,number,hk⟩ : ∃ k : Usize, (if n < a then ok n else ok a) = ok k ∧
          k.val = min n.val a.val := by
        split
        · exact ⟨n,rfl,by scalar_tac⟩
        · exact ⟨a,rfl,by scalar_tac⟩
      obtain ⟨start,minus,atStart⟩ := usize_sub_ok (x := stop) (y := k) (by omega)
      have offset : start.val = childStart kidsB L i.val := by omega
      have covered : MarksAfter positions.val L start.val :=
        fun j bound => marks j (by omega)
      obtain ⟨b,run,good⟩ := Lemma.Proofs.spec_imp_exists
        (group_fits_spec (ps := positions.deref) hin (by rw [deref_val]; exact rows)
          valid start stop (by omega) room (by rw [deref_val]; exact covered))
      have mark : Marked {p with children_fit := b} L[i.val].1 := by
        change b = true ↔ _
        rw [good,child_block walk atI,advance,← cursor,← offset]
        rfl
      simp only [more,ite_true,sub,bind_ok,vec_index_ok get,
        vec_index_ok atNode,count,parts,number,minus,run,vec_index_mut_ok get,uncurry]
      simp only [spec_ok,alloc.vec.Vec.set_val_eq]
      refine ⟨⟨keep_rep rows get b,by omega,by omega,offset,?_⟩,by omega⟩
      intro j bound pos it atP hit
      by_cases same : i.val = j
      · subst j
        rw [List.getElem?_set_self (by rw [rows.length_eq]; exact inside)] at atP
        rw [atI] at hit
        cases atP
        cases hit
        exact mark
      · rw [List.getElem?_set_ne (by omega)] at atP
        exact marks j (by omega) pos it atP hit
    · have zero : next.val = 0 := by scalar_tac
      simp only [more,ite_false,spec_ok]
      exact ⟨rows,zero ▸ marks⟩
  · simp only [alloc.vec.Vec.len_val,rep.length_eq]
    exact ⟨rep,le_rfl,le_rfl,walk.endStart.symm,fun i ge _ _ _ hit =>
      False.elim ((Nat.not_lt.mpr ge) (List.getElem?_eq_some_iff.mp hit).choose)⟩

end Lemma.Link.SC
