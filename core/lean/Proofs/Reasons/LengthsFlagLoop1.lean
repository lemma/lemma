module
public import Proofs.Reasons.LengthsFlagWalk
public import Proofs.Reasons.LengthsFlagPushed
public import Proofs.Reasons.TypingDecisions
public import Proofs.Reasons.TypingNoTypeKids
public import Proofs.Reasons.TypingNoTypeExpand

/-! `FlagLengths`: `reachable_loop1` walks the chain from the root and types the operand of every
list operator that the path enters the body of. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The state of `reachable_loop1` at `c` positions left: the trail of the last position done, and the
scope that the walk of the names has there (while the flag holds), or that the walk of the names
fails (once the flag is false). -/
def LfInv (rp : ir.program.Program) (P : Program) (dl : Nat) (nodes : List plan.lengths_reasons.Walked)
    (e0 : Expr) (ns ch : List Nat) (q : plan.typing.Scope × Bool × Usize) : Prop :=
  q.2.2.val ≤ ch.length ∧ ∃ pq pe pns, Trail rp nodes e0 pq pe pns (ch.drop q.2.2.val) ∧
    (q.2.1 = true → ∃ Γ' x, Walk P.NameStep pns ⟨dl, []⟩ e0 Γ' x ∧ ScopeRep q.1 Γ' ∧
      Scope.WF P Γ' ∧ Γ'.binders.length ≤ pns.length ∧ Γ'.definition = dl) ∧
    (q.2.1 = false → ¬ ∃ Γ' x, Walk P.NameStep ns ⟨dl, []⟩ e0 Γ' x)

theorem lf_stepN_plain (P : Program) (Γ : Scope) (e : Expr) (i : Nat)
    (h : e.bodyOp? = none ∨ i ≠ 1) : SC.stepN P Γ e i = some Γ := by
  unfold SC.stepN
  rcases hb : e.bodyOp? with _ | ⟨l, b⟩
  · rfl
  · rcases h with h | h
    · rw [hb] at h; cases h
    · simp [h]

/-- A step of the walk of the names that does not enter the body of a list operator. -/
theorem lf_snoc_plain (P : Program) {ns : List Nat} {Γ0 Γ' : Scope} {e0 pe e : Expr} {i : Nat}
    (hw : Walk P.NameStep ns Γ0 e0 Γ' pe) (hpart : pe.parts[i]? = some e)
    (h : pe.bodyOp? = none ∨ i ≠ 1) : Walk P.NameStep (ns ++ [i]) Γ0 e0 Γ' e :=
  Walk.snoc hw ((SC.nameStep_iff P Γ' pe i Γ' e).mpr ⟨hpart, lf_stepN_plain P Γ' pe i h⟩)

theorem lf_no_walk_of_prefix (P : Program) {ns pns rest : List Nat} {Γ0 : Scope} {e0 : Expr}
    (hns : ns = pns ++ rest) (h : ¬ ∃ Γ' x, Walk P.NameStep pns Γ0 e0 Γ' x) :
    ¬ ∃ Γ' x, Walk P.NameStep ns Γ0 e0 Γ' x := by
  rintro ⟨Γ', x, hw⟩
  rw [hns] at hw
  obtain ⟨c1, n1, h1, -⟩ := lf_walk_split P.NameStep pns rest _ _ _ _ hw
  exact h ⟨c1, n1, h1⟩

theorem lf_blocked (P : Program) {pns : List Nat} {dl : Nat} {e0 pe l b : Expr} {Γ' : Scope}
    (hb : pe.bodyOp? = some (l, b)) (hwalk : Walk P.NameStep pns ⟨dl, []⟩ e0 Γ' pe)
    (hno : ∀ E, ¬ Typed.LeastElem P Γ' l E) :
    ¬ ∃ Γ2 x2, Walk P.NameStep (pns ++ [1]) ⟨dl, []⟩ e0 Γ2 x2 := by
  rintro ⟨Γ2, x2, hw2⟩
  obtain ⟨c1, n1, h1, h2⟩ := lf_walk_split P.NameStep pns [1] _ _ _ _ hw2
  obtain ⟨rfl, rfl⟩ := lf_walk_unique P pns _ _ _ _ _ _ h1 hwalk
  obtain ⟨c3, n3, hs, hh1, hh2⟩ := h2
  subst hh1; subst hh2
  unfold Program.NameStep at hs
  obtain ⟨-, hs⟩ := hs
  simp only [hb, ↓reduceIte] at hs
  obtain ⟨E, hE, -⟩ := hs
  exact hno E hE

theorem lf_entered (P : Program) {pns : List Nat} {dl : Nat} {e0 pe l b e : Expr} {Γ' : Scope} {E : Elem}
    (hb : pe.bodyOp? = some (l, b)) (hwalk : Walk P.NameStep pns ⟨dl, []⟩ e0 Γ' pe)
    (hpart : pe.parts[1]? = some e) (hE : Typed.LeastElem P Γ' l E) :
    Walk P.NameStep (pns ++ [1]) ⟨dl, []⟩ e0 (Γ'.push (.elem E)) e := by
  refine Walk.snoc hwalk ?_
  unfold Program.NameStep
  refine ⟨hpart, ?_⟩
  simp only [hb, ↓reduceIte]
  exact ⟨E, hE, rfl⟩

theorem reachable_loop1_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hinp : PlanInputs rp ra P A) (d : Usize) (dl : Nat)
    (hd : NatRep d dl) (nodes : Slice plan.lengths_reasons.Walked) (e0 : Expr) (a0 : Ann)
    (hfit : Ann.Fits a0 e0) (hsz : a0.size < nameLimit) (j0 : Nat) (ej : Expr) (ns ch : List Nat)
    (hT : Trail rp nodes.val e0 j0 ej ns ch) (chv : alloc.vec.Vec Usize)
    (hchv : chv.val.map (·.val) = ch) :
    Spec' (plan.lengths_reasons.reachable_loop1 rp d nodes chv
        { definition := d, binders := alloc.vec.Vec.new ir.syntax.Ty } true (alloc.vec.Vec.len chv))
      (fun b => b = true ↔ ∃ Γ' x, Walk P.NameStep ns ⟨dl, []⟩ e0 Γ' x) := by
  have hp64 : Platform64 := hinp.2.2.2.2.1.1
  have hNd := tyDec_tmNeeds hp64
  have hlenchv : chv.val.length = ch.length := by rw [← hchv]; simp
  unfold plan.lengths_reasons.reachable_loop1
  apply loop_spec' (measure := fun (q : plan.typing.Scope × Bool × Usize) => q.2.2.val)
    (inv := LfInv rp P dl nodes.val e0 ns ch)
    (post := fun b : Bool => b = true ↔ ∃ Γ' x, Walk P.NameStep ns ⟨dl, []⟩ e0 Γ' x)
  · rintro ⟨scope, ok1, c⟩ ⟨hc, pq, pe, pns, hTr, hok, hno⟩
    simp only at hc hTr hok hno ⊢
    unfold plan.lengths_reasons.reachable_loop1.body
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Spec'.of_ok (by simpa using hno rfl)
    | true =>
      simp only [↓reduceIte]
      by_cases hcz : c > 0#usize
      · simp only [hcz, ↓reduceIte]
        have hcpos : 0 < c.val := by scalar_tac
        have hc1 : c.val - 1 < ch.length := by omega
        obtain ⟨q', pe', pns', hTq0, rest', hrest'⟩ := hT.drop (c.val - 1) (by omega)
        have hdrop : ch.drop (c.val - 1) = ch[c.val - 1] :: ch.drop c.val := by
          have e1 := List.drop_eq_getElem_cons (l := ch) (i := c.val - 1) hc1
          have e2 : c.val - 1 + 1 = c.val := by omega
          rw [e1, e2]
        have hTq := hTq0
        rw [hdrop] at hTq
        rcases hTq.cases' with ⟨-, -, -, hch0⟩ | ⟨w, pj, pe_p, ns_p, ch'', hw, hj, hpar, hlt, hp, hpart, he, hns', hch⟩
        · simp at hch0
        · have hq' : q' = ch[c.val - 1] := (List.cons.inj hch).1.symm
          have hch'' : ch'' = ch.drop c.val := (List.cons.inj hch).2.symm
          subst hch''
          obtain ⟨hpj, hpe, hnsp⟩ := hp.unique hTr
          subst hpj; subst hpe; subst hnsp
          obtain ⟨w1, hw1, hw1e⟩ := hTr.node
          sstep c1 hc1v
          have hc1v' : c1.val = c.val - 1 := hc1v
          have hh1 : (chv.val.map (·.val))[c.val - 1]? = some ch[c.val - 1] := by
            rw [hchv]; exact List.getElem?_eq_getElem hc1
          rw [List.getElem?_map] at hh1
          obtain ⟨nU, hnU, hnUv⟩ : ∃ nU, chv.val[c.val - 1]? = some nU ∧ nU.val = ch[c.val - 1] := by
            cases hv : chv.val[c.val - 1]? with
            | none => rw [hv] at hh1; simp at hh1
            | some nU => rw [hv] at hh1; exact ⟨nU, rfl, by simpa using hh1⟩
          simp only [alloc.vec.Vec.index_slice_index]
          rw [vec_idx c1 (by rw [hc1v']; exact hnU)]
          simp only [bind_ok]
          have hwn : nodes.val[nU.val]? = some w := by rw [hnUv, ← hq']; exact hw
          rw [slice_at nU hwn]
          simp only [bind_ok]
          have hw1' : nodes.val[w.parent.val]? = some w1 := by rw [hpar]; exact hw1
          rw [slice_at w.parent hw1']
          simp only [bind_ok]
          obtain ⟨n1, hn1⟩ := PremNode_of_rep hw1e
          rw [vec_idx w1.expr hn1]
          simp only [bind_ok]
          obtain ⟨o, ho, hmatch⟩ := ExprRep.body_op_rep hw1e hn1
          rw [ho]
          simp only [bind_ok]
          obtain ⟨Γ', x, hwk, hsc, hwf, hbl, hdef⟩ := hok rfl
          have hxe : x = pe_p := hTr.walk_expr P _ _ x hwk
          subst hxe
          subst hns'
          have key : ∀ (scope' : plan.typing.Scope) (ok' : Bool),
              (ok' = true → ∃ Γ'' x'', Walk P.NameStep (ns_p ++ [w.index.val]) ⟨dl, []⟩ e0 Γ'' x'' ∧
                ScopeRep scope' Γ'' ∧ Scope.WF P Γ'' ∧
                Γ''.binders.length ≤ (ns_p ++ [w.index.val]).length ∧ Γ''.definition = dl) →
              (ok' = false → ¬ ∃ Γ'' x'', Walk P.NameStep ns ⟨dl, []⟩ e0 Γ'' x'') →
              LfInv rp P dl nodes.val e0 ns ch (scope', ok', c1) ∧ c1.val < c.val := by
            intro scope' ok' h1 h2
            refine ⟨⟨by simp only []; omega, q', pe', ns_p ++ [w.index.val], ?_, ?_, ?_⟩, by omega⟩
            · simp only []; rw [hc1v']; exact hTq0
            · exact h1
            · exact h2
          cases o with
          | none =>
            have hb : x.bodyOp? = none := by
              cases hh : x.bodyOp? with
              | none => rfl
              | some q => rw [hh] at hmatch; exact hmatch.elim
            dsimp only
            exact Spec'.of_ok (key scope true (fun _ => ⟨Γ', pe', lf_snoc_plain P hwk hpart (Or.inl hb),
              hsc, hwf, by simp; omega, hdef⟩) (fun h => by cases h))
          | some p =>
            obtain ⟨operand, bb⟩ := p
            obtain ⟨xl, xb, hb⟩ : ∃ l b, x.bodyOp? = some (l, b) := by
              cases hh : x.bodyOp? with
              | none => rw [hh] at hmatch; exact hmatch.elim
              | some q => exact ⟨q.1, q.2, rfl⟩
            rw [hb] at hmatch
            obtain ⟨hnp, hxa, hyb⟩ := hmatch
            dsimp only
            by_cases hi : w.index = 1#usize
            · simp only [hi, ↓reduceIte]
              have hidx : w.index.val = 1 := by rw [hi]; rfl
              have hpart1 : x.parts[1]? = some pe' := by rw [hidx] at hpart; exact hpart
              have hns1 : ns = (ns_p ++ [1]) ++ rest' := by rw [hrest', hidx]
              obtain ⟨a', hfa', hlena⟩ := hTr.fits hfit
              obtain ⟨ax, ay, haxy, hfax, hfay⟩ := fits_two hfa' (bodyOp_two hb)
              have hszx : ax.size < nameLimit := by
                have := part_size_lt (a := a') (a' := ax) (i := 0) (by rw [haxy]; rfl)
                omega
              have hbl' : Γ'.binders.length < nameLimit := by
                have : 0 < a'.size := by rw [Ann.size_eq]; omega
                omega
              obtain ⟨o1, ho1, hm1⟩ := tyDec_leastType rp ra P A scope operand Γ' xl hinp hwf hsc hxa
                ⟨ax, hfax, hszx⟩ hbl'
              refine Spec'.bind (Spec'.of_ok' ho1 hm1 : Spec' (plan.typing.least_type rp scope operand)
                (fun o => match o with
                  | some t => ∃ T, TyRep t T ∧ Typed.Least P Γ' xl T
                  | none => ∀ T, ¬ Typed P Γ' xl T)) ?_
              intro o2 hm2
              refine Spec'.bind (Spec'.of_spec (rk_list_element_least hwf o2 hm2)) ?_
              intro o3 hm3
              cases o3 with
              | none =>
                exact Spec'.of_ok (key scope false (fun h => by cases h) (fun _ =>
                  lf_no_walk_of_prefix P hns1 (lf_blocked P hb hwk hm3)))
              | some e1 =>
                obtain ⟨E, hE, hLE⟩ := hm3
                refine Spec'.bind (pushed_spec hp64 hNd.types.cloneElem hNd.types.cloneTy d dl hd
                  scope Γ' hsc hbl' e1 E hE) ?_
                intro scope1 hs1
                refine Spec'.of_ok (key scope1 true (fun _ => ⟨Γ'.push (.elem E), pe', ?_, ?_, ?_,
                  ?_, ?_⟩) (fun h => by cases h))
                · rw [hidx]; exact lf_entered P hb hwk hpart1 hLE
                · refine ⟨?_, hs1.2⟩
                  simpa [Scope.push, hdef] using hs1.1
                · exact Typing.scopeWF_push hwf (Typing.Typed.wf hLE.1 hwf)
                · simp [Scope.push]; omega
                · simpa [Scope.push] using hdef
            · simp only [hi, ↓reduceIte]
              have hne : w.index.val ≠ 1 := fun h => hi (by scalar_tac)
              exact Spec'.of_ok (key scope true (fun _ => ⟨Γ', pe', lf_snoc_plain P hwk hpart (Or.inr hne),
                hsc, hwf, by simp; omega, hdef⟩) (fun h => by cases h))
      · simp only [hcz, ↓reduceIte]
        have hc0 : c.val = 0 := by scalar_tac
        rw [hc0, List.drop_zero] at hTr
        obtain ⟨-, -, rfl⟩ := hTr.unique hT
        obtain ⟨Γ', x, hw, -⟩ := hok rfl
        exact Spec'.of_ok (by simpa using ⟨Γ', x, hw⟩)
  · obtain ⟨q, pe, pns, htr, rest, hrest⟩ := hT.drop ch.length le_rfl
    have hlen : (alloc.vec.Vec.len chv).val = ch.length := by simp [hlenchv]
    refine ⟨by simp [hlen], q, pe, pns, by simpa [hlen] using htr, ?_, ?_⟩
    · intro _
      rw [List.drop_length] at htr
      rcases htr.cases' with ⟨h0, h1, h2, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hch⟩
      · rw [h2]
        exact ⟨⟨dl, []⟩, e0, ⟨rfl, rfl⟩, ⟨hd, by simp [alloc.vec.Vec.new]⟩, fun T hT => by simp at hT,
          by simp, rfl⟩
      · simp at hch
    · intro h; cases h

end Lemma.Link
