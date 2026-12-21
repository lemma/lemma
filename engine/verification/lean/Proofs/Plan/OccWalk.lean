module
public import Proofs.Plan.Pl2Roots
public import Proofs.Plan.WidthInputs
public import Proofs.Machine.History
public import Proofs.Plan.OccChildren
public import Proofs.Plan.WriteOccurrence
public import Proofs.Plan.Pl2Base

/-! `occurrences` of `engine/src/core/plan/occurrences.rs` is `Expr.occ`: a walk with a stack whose items
above `top` are stale, and that overwrites them. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem take_set_succ {α : Type _} (l : List α) (k : Nat) (x : α) (h : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [h, ↓reduceIte]
  have hk : (List.take k l).length = k := by simp; omega
  rw [List.take_append]
  simp [hk]

/-- The loop that pushes the children, the last one first, over the stale items of the stack. -/
theorem push_kids_spec (kids stack0 : alloc.vec.Vec plan.occurrences.Occurrence)
    {ra : ir.annotations.Annotations} {node : ir.program.Node} {o : plan.occurrences.Occurrence}
    (top0 i0 : Usize) (htop : top0.val ≤ stack0.val.length) (hi : kids.val.length ≤ i0.val)
    (view : ChildView node ra o i0 i0.val kids)
    (hcap : top0.val + kids.val.length < Usize.max) :
    plan.occurrences.push_children_loop directRoots node ra o.expr o.in_body o.ann stack0 top0 () i0 i0 ⦃ result =>
      ∃ r : alloc.vec.Vec plan.occurrences.Occurrence × Usize, result = (.Ok r.2,r.1,()) ∧
      r.2.val = top0.val + kids.val.length ∧
      r.1.val.take r.2.val = stack0.val.take top0.val ++ kids.val.reverse ∧
      r.1.val.length = max stack0.val.length (top0.val + kids.val.length) ⦄ := by
  unfold plan.occurrences.push_children_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.occurrences.Occurrence × Usize × plan.occurrences.Direct × Usize) => q.2.2.2.val)
    (inv := fun q => q.2.1.val + min q.2.2.2.val kids.val.length = top0.val + kids.val.length ∧ q.2.2.2.val ≤ i0.val ∧
      q.2.1.val ≤ q.1.val.length ∧
      q.1.val.take q.2.1.val = stack0.val.take top0.val ++ (kids.val.drop q.2.2.2.val).reverse ∧
      q.1.val.length = max stack0.val.length q.2.1.val)
  · rintro ⟨stack, top, ⟨⟩, i⟩ ⟨hsum, hik, htl, htake, hlen⟩
    simp only at hsum hik htl htake hlen ⊢
    unfold plan.occurrences.push_children_loop.body
    simp only []
    split
    · rename_i hc
      have hi0 : 0 < i.val := by simpa [UScalar.lt_equiv] using hc
      step as ⟨i1, hi1⟩
      have atChild := view i1 (by omega)
      by_cases hkl : i1.val < kids.val.length
      case neg =>
        rw [List.getElem?_eq_none (by omega)] at atChild
        simp only [atChild,bind_ok,spec_ok]
        refine ⟨by omega,by omega,htl,?_,hlen,by omega⟩
        rw [htake,List.drop_eq_nil_of_le (by omega : kids.val.length ≤ i.val),
          List.drop_eq_nil_of_le (by omega : kids.val.length ≤ i1.val)]
      rw [List.getElem?_eq_getElem hkl] at atChild
      simp only [atChild,bind_ok]
      have hdrop : kids.val.drop i1.val = kids.val[i1.val] :: kids.val.drop i.val := by
        rw [List.drop_eq_getElem_cons hkl]
        congr 2
        omega
      by_cases hlt : top < alloc.vec.Vec.len stack
      · have hlt' : top.val < stack.val.length := by simpa [UScalar.lt_equiv] using hlt
        have hs2 : stack[top.val]? = some stack.val[top.val] := List.getElem?_eq_getElem hlt'
        simp only [hlt, ite_true, alloc.vec.Vec.index_usize, alloc.vec.Vec.index_mut_usize,
          hs2]
        step as ⟨t1, ht1⟩
        refine ⟨by omega, by omega, ?_, ?_, ?_, by omega⟩
        · simp only [alloc.vec.Vec.set_val_eq, List.length_set]
          omega
        · simp only [alloc.vec.Vec.set_val_eq]
          rw [ht1, take_set_succ _ _ _ hlt', htake, hdrop]
          simp
        · simp only [alloc.vec.Vec.set_val_eq, List.length_set]
          rw [ht1, hlen]
          omega
      · have hlt' : ¬ top.val < stack.val.length := by simpa [UScalar.lt_equiv] using hlt
        have hst : top.val = stack.val.length := by omega
        simp only [hlt, ite_false]
        have hcap2 : stack.val.length < Usize.max := by omega
        obtain ⟨stack1,wr,hst1⟩ := direct_write true stack kids.val[i1.val] hcap2
        simp only [wr,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        step as ⟨t1, ht1⟩
        refine ⟨by omega, by omega, ?_, ?_, ?_, by omega⟩
        · rw [ht1, hst1]; simp; omega
        · have hts : stack.val = List.take top0.val stack0.val ++ (List.drop i.val kids.val).reverse := by
            rw [← htake, hst, List.take_length]
          rw [ht1, hst1, hst, List.take_of_length_le (by simp), hdrop, List.reverse_cons, ← List.append_assoc, ← hts]
        · rw [ht1, hst1]
          simp only [List.length_append, List.length_singleton]
          omega
    · rename_i hc
      have hi0 : i.val = 0 := by
        have : ¬ 0 < i.val := by simpa [UScalar.lt_equiv] using hc
        omega
      simp only [spec_ok]
      refine ⟨(stack,top),rfl,by dsimp only; omega, ?_, ?_⟩
      · rw [htake, hi0]; simp
      · rw [hlen]; congr 1; omega
  · refine ⟨by simp; omega, le_rfl, htop, ?_, ?_⟩
    · show stack0.val.take top0.val = stack0.val.take top0.val ++ (kids.val.drop i0.val).reverse
      simp [List.drop_eq_nil_of_le hi]
    · show stack0.val.length = max stack0.val.length top0.val
      omega


theorem ow_forall₂_mem_left {α β : Type _} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} (ha : a ∈ l1) : ∃ b ∈ l2, R a b := by
  induction h with
  | nil => simp at ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hab⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

theorem ow_forall₂_mem_right {α β : Type _} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {b : β} (hb : b ∈ l2) : ∃ a ∈ l1, R a b := by
  induction h with
  | nil => simp at hb
  | cons hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hab⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem forall₂_concat_inv {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β} {a : α} {b : β}, List.Forall₂ R (l ++ [a]) (m ++ [b]) →
      List.Forall₂ R l m ∧ R a b
  | [], [], a, b, h => by
    simp only [List.nil_append] at h
    cases h with | cons h _ => exact ⟨.nil, h⟩
  | [], _ :: _, a, b, h => by
    have := h.length_eq
    simp at this
  | _ :: _, [], a, b, h => by
    have := h.length_eq
    simp at this
  | x :: l, y :: m, a, b, h => by
    simp only [List.cons_append] at h
    cases h with
    | cons h1 h2 =>
      obtain ⟨h3, h4⟩ := forall₂_concat_inv h2
      exact ⟨.cons h1 h3, h4⟩

/-- The occurrences of an occurrence are itself and those of its children. -/
theorem occOf_cons (it : Expr × Bool × Ann) :
    occOf it = it :: (kidsOf it.2.1 it.2.2 it.1).flatMap occOf := by
  obtain ⟨e, b, a⟩ := it
  exact occB_unfold b a e

theorem flatMap_occOf_length (L : List (Expr × Bool × Ann)) :
    L.length ≤ (L.flatMap occOf).length := by
  induction L with
  | nil => simp
  | cons it rest ih =>
    rw [List.flatMap_cons, List.length_append, occOf_cons]
    simp only [List.length_cons]
    omega

/-- The walk takes the last of the stack, and puts its children, the first last. -/
theorem occ_step (T O Lr0 : List (Expr × Bool × Ann)) (it : Expr × Bool × Ann)
    (h : T = O ++ (Lr0 ++ [it]).reverse.flatMap occOf) :
    T = (O ++ [it]) ++
      (Lr0 ++ (kidsOf it.2.1 it.2.2 it.1).reverse).reverse.flatMap occOf := by
  rw [h]
  simp only [List.reverse_append, List.reverse_reverse, List.flatMap_append, List.reverse_singleton,
    List.flatMap_cons, occOf_cons it, List.append_assoc, List.cons_append,
    List.nil_append]


/-- The parts of an expression of a program are no more than a `Vec` of the Rust holds. -/
theorem hasExpr_parts_of_counted {P : Program} (hc : P.Counted) {e : Expr} (h : P.HasExpr e) :
    e.parts.length ≤ Usize.max := by
  obtain ⟨-, -, -, -, -, -, hex, -⟩ := hc
  have hc := (hex e h).1
  have hm : 4294967295 ≤ Usize.max := by scalar_tac
  unfold nameLimit at hc
  omega

theorem mem_of_mem_pending {T O Lr : List (Expr × Bool × Ann)} {it : Expr × Bool × Ann}
    (hT : T = O ++ Lr.reverse.flatMap occOf) (h : it ∈ Lr) : it ∈ T := by
  rw [hT]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨it, List.mem_reverse.mpr h, ?_⟩)
  rw [occOf_cons it]
  exact List.mem_cons_self

/-- The children that `children` makes are expressions of the parts of the node. -/
theorem children_ids_lt {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    (hwf : WfExprs rp.exprs.nodes.val) (o : plan.occurrences.Occurrence) (e : Expr) (x : Ann)
    (hE : ExprRep rp.exprs.nodes.val o.expr.val e) (v : alloc.vec.Vec plan.occurrences.Occurrence)
    (hv : List.Forall₂ (OccurrenceRep rp ra) v.val (kidsOf o.in_body x e)) :
    ∀ k ∈ v.val, k.expr.val < o.expr.val := by
  intro k hk
  obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hE
  have hPR := ExprRep.parts_rep hE hn
  obtain ⟨it, hit, hrk⟩ := ow_forall₂_mem_left hv hk
  have hp := kidsOf_mem_parts hit
  obtain ⟨j, hj, hjr⟩ := ow_forall₂_mem_right hPR hp
  have := hwf.2.1 _ _ _ hrk.1 hjr
  rw [this]
  exact hwf.1 _ _ hn _ hj


abbrev OccState := alloc.vec.Vec plan.occurrences.Occurrence × plan.occurrences.Direct ×
  alloc.vec.Vec plan.occurrences.Occurrence × Usize

abbrev occBody (rp : ir.program.Program) (ra : ir.annotations.Annotations) (q : OccState) :=
  plan.occurrences.walk_stack_loop.body directRoots rp ra q.1 q.2.1 q.2.2.1 q.2.2.2

/-- The allocated stack includes every stale slot above the cursor. -/
def OccPending (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (T : List (Expr × Bool × Ann)) (q : OccState) : Prop :=
  ∃ O Lr : List (Expr × Bool × Ann),
    List.Forall₂ (OccurrenceRep rp ra) q.1.val O ∧
    List.Forall₂ (OccurrenceRep rp ra) (q.2.2.1.val.take q.2.2.2.val) Lr ∧
    T = O ++ Lr.reverse.flatMap occOf ∧ q.2.2.2.val ≤ q.2.2.1.val.length ∧
    q.2.2.1.val.length ≤ T.length

/-- The stack of the walk stands for the occurrences that are left. -/
theorem occ_loop_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : WalkInputs rp ra P A) (T : List (Expr × Bool × Ann))
    (hTb : T.length ≤ Usize.max) (hH : ∀ it ∈ T, P.HasExpr it.1)
    (out stack : alloc.vec.Vec plan.occurrences.Occurrence) (top : Usize)
    (O Lr : List (Expr × Bool × Ann))
    (hO : List.Forall₂ (OccurrenceRep rp ra) out.val O)
    (hS : List.Forall₂ (OccurrenceRep rp ra) (stack.val.take top.val) Lr)
    (hT : T = O ++ Lr.reverse.flatMap occOf) (htl : top.val ≤ stack.val.length)
    (hsl : stack.val.length ≤ T.length) :
    plan.occurrences.walk_stack_loop directRoots rp ra out () stack top ⦃ r =>
      Lemma.Machine.History (occBody rp ra) (fun q _ => OccPending rp ra T q)
        (out,(),stack,top) r ∧
      ∃ v, r = (.Ok (),v,()) ∧ List.Forall₂ (OccurrenceRep rp ra) v.val T ⦄ := by
  obtain ⟨hprog, hwf, hann, hwa, hrep, harep⟩ := hin
  unfold plan.occurrences.walk_stack_loop
  apply QueryWorld.invariantHistory
    (measure := fun (q : OccState) =>
      ((q.2.2.1.val.take q.2.2.2.val).map (fun r => wt r.expr.val)).sum)
    (inv := OccPending rp ra T)
  · rintro ⟨out, ⟨⟩, stack, top⟩ ⟨O, Lr, hO, hS, hT, htl, hsl⟩
    simp only [OccPending] at hO hS hT htl hsl ⊢
    unfold plan.occurrences.walk_stack_loop.body
    split
    · rename_i hc
      have htop0 : 0 < top.val := by simpa [UScalar.lt_equiv] using hc
      step as ⟨top1, htop1⟩
      have hlt1 : top1.val < stack.val.length := by omega
      have hs2 : stack[top1.val]? = some stack.val[top1.val] := List.getElem?_eq_getElem hlt1
      simp only [alloc.vec.Vec.index_usize, hs2, bind_ok]
      -- the pending items: the last one is the top of the stack
      have hLrlen : Lr.length = top.val := by
        have := hS.length_eq
        simp only [List.length_take] at this
        omega
      obtain ⟨Lr0, it, rfl⟩ : ∃ Lr0 it, Lr = Lr0 ++ [it] :=
        ⟨Lr.dropLast, Lr.getLast (by intro h; rw [h] at hLrlen; simp at hLrlen; omega),
          (List.dropLast_append_getLast _).symm⟩
      have hLr0 : Lr0.length = top1.val := by
        simp only [List.length_append, List.length_singleton] at hLrlen; omega
      have htk : stack.val.take top.val = stack.val.take top1.val ++ [stack.val[top1.val]] := by
        have : top.val = top1.val + 1 := by omega
        rw [this, List.take_add_one, List.getElem?_eq_getElem hlt1]
        simp
      rw [htk] at hS
      obtain ⟨hS0, hSo⟩ := forall₂_concat_inv hS
      obtain ⟨e', b', a'⟩ := it
      obtain ⟨hE, hb, hX⟩ := hSo
      simp only at hE hb hX
      have hit : (e', b', a') ∈ T := mem_of_mem_pending hT (by simp)
      have hHE : P.HasExpr e' := hH _ hit
      have hpl := hasExpr_parts_of_counted hrep.2.2.1 hHE
      -- the counts
      have hTlen : O.length + (Lr0.length + 1) ≤ T.length := by
        have h1 := flatMap_occOf_length (Lr0 ++ [(e', b', a')]).reverse
        have h2 : T.length = O.length + ((Lr0 ++ [(e', b', a')]).reverse.flatMap occOf).length := by
          rw [hT]; simp
        simp only [List.length_reverse, List.length_append, List.length_singleton] at h1
        omega
      have hOl : out.val.length = O.length := hO.length_eq
      have hol : out.val.length < Usize.max := by omega
      obtain ⟨out1,write,hout1⟩ := direct_write false out stack.val[top1.val] hol
      simp only [write,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨node,count,kv,get,cnt,_,hkrel,limit,view⟩ := children_view (rp := rp) hwa
        stack.val[top1.val] e' a' hE hX hpl
      have lookup : rp.exprs.nodes[stack.val[top1.val].expr.val]? = some node := get
      simp only [lookup,plan.occurrences.push_children,cnt,bind_ok]
      rw [hb] at hkrel
      have hkl : kv.val.length = (kidsOf b' a' e').length := hkrel.length_eq
      have hkle : kv.val.length ≤ e'.parts.length := by
        rw [hkl]; exact kidsOf_length_le _ _ _
      have hids := children_ids_lt hwf.1 stack.val[top1.val] e' a' hE kv (by rw [hb]; exact hkrel)
      have hT' : T = (O ++ [(e', b', a')]) ++
          (Lr0 ++ (kidsOf b' a' e').reverse).reverse.flatMap occOf :=
        occ_step T O Lr0 (e', b', a') hT
      have hTlen' : (O.length + 1) + (Lr0.length + (kidsOf b' a' e').length) ≤ T.length := by
        have h1 := flatMap_occOf_length (Lr0 ++ (kidsOf b' a' e').reverse).reverse
        have h2 : T.length = (O.length + 1) +
            ((Lr0 ++ (kidsOf b' a' e').reverse).reverse.flatMap occOf).length := by
          rw [hT']
          simp only [List.length_append, List.length_singleton]
        simp only [List.length_reverse, List.length_append] at h1
        omega
      have hlen : (alloc.vec.Vec.len kv).val = kv.val.length := alloc.vec.Vec.len_val kv
      have hcap : top1.val + (alloc.vec.Vec.len kv).val < Usize.max := by omega
      obtain ⟨result,call,⟨stack1,top2⟩,rfl,h2,h3,h4⟩ := spec_imp_exists
        (push_kids_spec kv stack top1 count (by omega) limit view (by omega))
      dsimp only at h2 h3 h4
      simp only [call,bind_ok,uncurry,spec_ok]
      refine ⟨⟨O ++ [(e', b', a')], Lr0 ++ (kidsOf b' a' e').reverse, ?_, ?_, hT', ?_, ?_⟩, ?_⟩
      · rw [hout1]
        exact List.rel_append hO (List.Forall₂.cons ⟨hE, hb, hX⟩ List.Forall₂.nil)
      · rw [h3]
        exact List.rel_append hS0 (List.rel_reverse hkrel)
      · omega
      · omega
      · rw [h3, htk]
        simp only [List.map_append, List.sum_append]
        have hlt := wt_sum_lt stack.val[top1.val].expr.val (kv.val.map (fun r => r.expr.val))
          (by intro k hk; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk; exact hids r hr)
          (by simp only [List.length_map]; omega)
        simp only [List.map_map, Function.comp_def] at hlt ⊢
        simp
        omega
    · rename_i hc
      have htop0 : top.val = 0 := by
        have : ¬ 0 < top.val := by simpa [UScalar.lt_equiv] using hc
        omega
      simp only [spec_ok]
      rw [htop0, List.take_zero] at hS
      cases hS
      exact ⟨out,rfl,by simpa [hT] using hO⟩
  · exact ⟨O, Lr, hO, hS, hT, htl, hsl⟩


theorem hasExpr_of_sub {P : Program} {e e' : Expr} (h : P.HasExpr e) (hs : e'.Sub e) :
    P.HasExpr e' := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, ?_⟩
  rcases h with ⟨m, hm, h⟩ | ⟨t, ht, r, hr, h⟩
  · exact Or.inl ⟨m, hm, Relation.ReflTransGen.trans hs h⟩
  · rcases h with h | rfl
    · exact Or.inr ⟨t, ht, r, hr, Or.inl (Relation.ReflTransGen.trans hs h)⟩
    · rcases Relation.ReflTransGen.cases_tail hs with rfl | ⟨b, -, hb⟩
      · exact Or.inr ⟨t, ht, r, hr, Or.inr rfl⟩
      · simp [Expr.parts] at hb

/-- The occurrences that the stack holds are those of the evidence of the expression. -/
theorem occ_list_bound {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) {a : plan.AnnRef} {x : Ann}
    (hX : AnnRefRep ra a x) (e : Expr) :
    (Expr.occ x e).length ≤ Usize.max := by
  have hwa := hin.2.2.2.1
  have h1 := occ_length_le x e
  have h2 := AnnRefRep.size_lt hin.2.2.2.2.2.2 hwa hX
  have h3 := nodeLimit_room.1
  omega

/-- A root extends the prefix already written for earlier roots. -/
theorem walk_history {rp ra P A} {expr : Usize} {a e x}
    (hin : WalkInputs rp ra P A) (hHE : P.HasExpr e)
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (hX : AnnRefRep ra a x)
    (out : alloc.vec.Vec plan.occurrences.Occurrence) (O : List (Expr × Bool × Ann))
    (prefixRep : List.Forall₂ (OccurrenceRep rp ra) out.val O)
    (prefixHas : ∀ it ∈ O, P.HasExpr it.1)
    (room : (O ++ Expr.occ x e).length ≤ Usize.max) :
    ∃ v, plan.occurrences.walk directRoots rp ra expr a out () = ok (.Ok (),v,()) ∧
      List.Forall₂ (OccurrenceRep rp ra) v.val (O ++ Expr.occ x e) ∧
      ∃ stack, (alloc.vec.Vec.new plan.occurrences.Occurrence).push
          ⟨expr,false,a⟩ = ok stack ∧
        Lemma.Machine.History (occBody rp ra) (fun q _ => OccPending rp ra (O ++ Expr.occ x e) q)
          (out,(),stack,1#usize) (.Ok (),v,()) := by
  have hsub := occ_sub x e
  have hH : ∀ it ∈ O ++ Expr.occ x e, P.HasExpr it.1 := by
    intro it hit
    exact (List.mem_append.mp hit).elim (prefixHas it) (fun h => hasExpr_of_sub hHE (hsub it h))
  have hT : O ++ Expr.occ x e = O ++ [((e, false, x) : Expr × Bool × Ann)].reverse.flatMap occOf := by
    simp [occOf,occB,Expr.occ]
  have hlen1 : 1 ≤ (Expr.occ x e).length := by
    rw [Expr.occ_eq, occB_unfold]; simp
  obtain ⟨stack, init, hst⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.push_spec
    (alloc.vec.Vec.new plan.occurrences.Occurrence) ⟨expr,false,a⟩ (by simp [alloc.vec.Vec.new]; scalar_tac))
  obtain ⟨r, run, path, v, rfl, rep⟩ := Lemma.Proofs.spec_imp_exists (occ_loop_spec hin _ room hH out stack
    1#usize O [(e, false, x)] prefixRep (by
      rw [hst]
      exact List.Forall₂.cons ⟨hE, rfl, hX⟩ List.Forall₂.nil)
    hT (by simp [hst]) (by simp [hst]; omega))
  refine ⟨v,?_,rep,stack,init,path⟩
  simp only [plan.occurrences.walk,plan.occurrences.walk_stack,directRoots,
    plan.occurrences.Direct.Insts.Lemma_irPlanOccurrencesRootBuffer.write,
    init,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at run ⊢
  exact run

/-- Start the history with the push of this root into the empty stack. -/
theorem occurrences_history {rp ra P A} {expr : Usize} {a e x}
    (hin : PlanInputs rp ra P A) (hHE : P.HasExpr e)
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (hX : AnnRefRep ra a x) :
    ∃ v, plan.occurrences.occurrences rp ra expr a = ok v ∧
      List.Forall₂ (OccurrenceRep rp ra) v.val (Expr.occ x e) ∧
      ∃ stack, (alloc.vec.Vec.new plan.occurrences.Occurrence).push
          ⟨expr,false,a⟩ = ok stack ∧
        Lemma.Machine.History (occBody rp ra) (fun q _ => OccPending rp ra (Expr.occ x e) q)
          (alloc.vec.Vec.new _,(),stack,1#usize) (.Ok (),v,()) := by
  obtain ⟨v,run,rep,stack,init,path⟩ :=
    walk_history hin.walk hHE hE hX (alloc.vec.Vec.new _) [] List.Forall₂.nil
      (by simp) (occ_list_bound hin hX e)
  refine ⟨v,?_,rep,stack,init,path⟩
  unfold plan.occurrences.occurrences
  simp only [directRoots] at run
  rw [run,bind_ok]
  rfl

theorem Produce.occurrences_proof : Produce.occurrences := by
  intro rp ra P A expr a e x hin hHE hE hX
  obtain ⟨v, run, rep, -⟩ := occurrences_history hin hHE hE hX
  exact ⟨v, run, rep⟩

theorem hasExpr_parts_le {P : Program} (hrep : P.Fits) {e : Expr} (h : P.HasExpr e) :
    e.parts.length ≤ Usize.max :=
  hasExpr_parts_of_counted hrep.2.2.1 h

end Lemma.Link
