module
public import Proofs.Plan.RankingCons

/-! `check_body` of `engine/src/core/plan/ranking.rs`: the rule `body`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem rk_nameLimit_lt {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) : nameLimit < Usize.max := by
  have hp : Lemma.Ir.Platform64 := hin.2.2.2.2.1.1
  rw [Lemma.Link.Meas.dim_usize_max hp]
  unfold nameLimit
  omega

/-- The shape trees of an expression with two parts. -/
theorem rk_two_fits {P : Program} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L) {e0 e1 : Expr}
    (hp : L.e.parts = [e0, e1]) :
    ∃ t0 t1, L.t.parts = [t0, t1] ∧ Ann.Fits t0 e0 ∧ t0.size < nameLimit ∧ Ann.Fits t1 e1 ∧
      t1.size < nameLimit := by
  obtain ⟨hf, hsz⟩ := hit.2.2.2.2.2
  have h := rk_fits_forall₂' hf hsz
  rw [hp] at h
  generalize L.t.parts = ts at h
  cases h with
  | cons hr1 h' =>
    cases h' with
    | cons hr2 h'' =>
      cases h'' with
      | nil => exact ⟨_, _, rfl, hr1.1, hr1.2, hr2.1, hr2.2⟩

/-- The element type of a body: the rule `body` holds at some element type exactly when it holds at
the least one. -/
theorem rk_body_exists {P : Program} {A : Annotations} {Γ : Scope} (hΓ : Scope.WF P Γ)
    {l b : Expr} {T0 : Ty} (hleast : Typed.Least P Γ l T0) (ops' : List (Nat × Nat)) (a1 : Ann) :
    (∃ E : Elem, Typed P Γ l (.list E) ∧ (∃ T₀, Typed P (Γ.push (.elem E)) b T₀) ∧
        Ranked P A (Γ.push (.elem E)) ops' b a1) ↔
      ∃ E0, rkListElem T0 = some E0 ∧ (∃ T₀, Typed P (Γ.push (.elem E0)) b T₀) ∧
        Ranked P A (Γ.push (.elem E0)) ops' b a1 := by
  refine rkP_body_witness hΓ hleast (Φ := fun E => (∃ T₀, Typed P (Γ.push (.elem E)) b T₀) ∧
    Ranked P A (Γ.push (.elem E)) ops' b a1) ?_ |>.trans ?_
  · intro E E' hsub hT hT' ⟨⟨T₀, hty⟩, hr⟩
    have hWF' : Scope.WF P (Γ.push (.elem E')) :=
      Typing.scopeWF_push hΓ (Typing.Typed.wf hT' hΓ)
    have hle := Typing.scopeLe_push (Typing.scopeLe_refl Γ) hsub
    exact ⟨⟨T₀, Typing.Typed.narrow hty _ hle hWF'⟩, Ranked.narrow hr _ hle hWF'
      (Typing.scopeWF_push hΓ (Typing.Typed.wf hT hΓ))⟩
  · exact Iff.rfl

theorem rk_check_body (hL : Decide.leastType) {P : Program} {A : Annotations}
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} (hin : PlanInputs rp ra P A)
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L)
    (l b : Usize) (el eb : Expr) (hbo : L.e.bodyOp? = some (el, eb)) (hel : ExprRep rp.exprs.nodes.val l.val el)
    (heb : ExprRep rp.exprs.nodes.val b.val eb) (hl : l.val < item.expr.val)
    (hb : b.val < item.expr.val) (stack : alloc.vec.Vec plan.ranking.Item)
    (hS : stack.val.length + L.t.size ≤ Usize.max) (hbn : L.Γ.binders.length + 1 < nameLimit)
    (hon : L.ops.length + 1 < nameLimit) :
    plan.ranking.check_body rp ra item l b stack ⦃ r => RkStep P A rp ra item L stack r ⦄ := by
  have hbig := rk_nameLimit_lt hin
  unfold plan.ranking.check_body
  obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
  rw [hi]
  simp only [bind_ok]
  have hep : L.e.parts = [el, eb] := Lemma.Ir.Expr.parts_of_bodyOp hbo
  have hRk := rkP_body_iff (P := P) (A := A) (Γ := L.Γ) (ops := L.ops) (a := L.a) hbo
  by_cases hc : i = 2#usize
  · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hl2 : L.a.parts.length = 2 := by rw [← hiv]; subst hc; rfl
    obtain ⟨a0, a1, happ⟩ := List.length_eq_two.mp hl2
    have hx0 : 0 < L.a.parts.length := by omega
    have hx1 : 1 < L.a.parts.length := by omega
    obtain ⟨p0, hp0, hprep0⟩ := AnnRefRep.part hin.2.2.2.1 hit.2.2.2.1 0#usize (by simpa using hx0)
    obtain ⟨p1, hp1, hprep1⟩ := AnnRefRep.part hin.2.2.2.1 hit.2.2.2.1 1#usize (by simpa using hx1)
    rw [hp0, hp1]
    simp only [bind_ok]
    have e0 : L.a.parts[(0#usize).val] = a0 := by simp [happ]
    have e1 : L.a.parts[(1#usize).val] = a1 := by simp [happ]
    rw [e0] at hprep0
    rw [e1] at hprep1
    have hb0 := rk_below hprep0 hit.2.2.2.1
    have hb1 := rk_below hprep1 hit.2.2.2.1
    step with hb0 as ⟨c0, hc0⟩
    have hfalse : ¬ Ranked P A L.Γ L.ops L.e L.a →
        RkStep P A rp ra item L stack (false, stack) :=
      fun h => ⟨fun _ => h, fun h' => absurd h' (by simp)⟩
    have hR' : Ranked P A L.Γ L.ops L.e L.a ↔ Ann.Below a0 L.a ∧ Ann.Below a1 L.a ∧
        Ranked P A L.Γ L.ops el a0 ∧ ∃ E : Elem, Typed P L.Γ el (.list E) ∧
          (∃ T₀, Typed P (L.Γ.push (.elem E)) eb T₀) ∧
          Ranked P A (L.Γ.push (.elem E)) ((a0.rank, a0.layer) :: L.ops) eb a1 := by
      rw [hRk]
      constructor
      · rintro ⟨al, ab, hp, hbl, hbb, hr, hrest⟩
        rw [happ] at hp
        simp only [List.cons.injEq, and_true] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨hbl, hbb, hr, hrest⟩
      · rintro ⟨hbl, hbb, hr, hrest⟩
        exact ⟨a0, a1, happ, hbl, hbb, hr, hrest⟩
    cases c0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact hfalse (fun h => by
        have := (hR'.mp h).1
        exact absurd (hc0.mpr this) (by simp))
    | true =>
      simp only [↓reduceIte]
      step with hb1 as ⟨c1, hc1⟩
      cases c1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact hfalse (fun h => by
          have := (hR'.mp h).2.1
          exact absurd (hc1.mpr this) (by simp))
      | true =>
        simp only [↓reduceIte]
        obtain ⟨t0, t1, htp, hf0, hs0, hf1, hs1⟩ := rk_two_fits hit hep
        have henv : RkEnv rp ra P A item.scope L.Γ := ⟨hin, hit.2.2.2.2.1, hit.2.1⟩
        obtain ⟨o, ho, hmatch⟩ := hL rp ra P A item.scope l L.Γ el hin hit.2.2.2.2.1 hit.2.1 hel
          ⟨t0, hf0, hs0⟩ (by omega)
        rw [ho]
        simp only [bind_ok]
        have hΓWF := hit.2.2.2.2.1
        cases o with
        | none =>
          have hle := rk_list_element none none (Or.inl ⟨rfl, rfl⟩)
          step with hle as ⟨o1, ho1⟩
          cases o1 with
          | none =>
            simp only [spec_ok]
            exact hfalse (fun h => by
              obtain ⟨E, hT, -⟩ := (hR'.mp h).2.2.2
              exact hmatch _ hT)
          | some e1 => simp at ho1
        | some t =>
          obtain ⟨T, hT, hleast⟩ := hmatch
          have hle := rk_list_element (some t) (some T) (Or.inr ⟨t, T, rfl, rfl, hT⟩)
          step with hle as ⟨o1, ho1⟩
          have hex := rk_body_exists (P := P) (A := A) (b := eb) hΓWF hleast
            ((a0.rank, a0.layer) :: L.ops) a1
          cases o1 with
          | none =>
            simp only [Option.bind_some] at ho1
            simp only [spec_ok]
            exact hfalse (fun h => by
              obtain ⟨E, hT', hrest⟩ := (hR'.mp h).2.2.2
              obtain ⟨E0, h0, -⟩ := hex.mp ⟨E, hT', hrest⟩
              rw [ho1] at h0; cases h0)
          | some e1 =>
            obtain ⟨E0, hEe, hlE⟩ := ho1
            simp only [Option.bind_some] at hlE
            dsimp only
            rw [TypesCloneElem_proof e1]
            simp only [bind_ok]
            have hTl : Typed P L.Γ el (.list E0) := rkP_typed_listElem hΓWF hleast hlE
            have hWFE : Elem.WF P L.Γ.definition E0 := Typing.Typed.wf hTl hΓWF
            have hblen : item.scope.binders.val.length = L.Γ.binders.length := hit.2.1.2.length_eq
            obtain ⟨s1, hps1, hs1d, hs1b⟩ := rkB_push_scope TypesCloneTy_proof item.scope
              (ir.syntax.Ty.Elem e1) (by omega)
            rw [hps1]
            simp only [bind_ok]
            have hS1 : ScopeRep s1 (L.Γ.push (.elem E0)) :=
              ⟨by rw [hs1d]; exact hit.2.1.1, by rw [hs1b]; exact .cons hEe hit.2.1.2⟩
            have hWF1 : Scope.WF P (L.Γ.push (.elem E0)) := Typing.scopeWF_push hΓWF hWFE
            obtain ⟨o2, ho2, hmatch2⟩ := hL rp ra P A s1 b (L.Γ.push (.elem E0)) eb hin hWF1 hS1 heb
              ⟨t1, hf1, hs1⟩ (by simp [Scope.push]; omega)
            rw [ho2]
            simp only [bind_ok]
            cases o2 with
            | none =>
              simp only [Option.isNone_none, ↓reduceIte, spec_ok]
              exact hfalse (fun h => by
                obtain ⟨E, hT', hrest⟩ := (hR'.mp h).2.2.2
                obtain ⟨E1, h0, hty, -⟩ := hex.mp ⟨E, hT', hrest⟩
                rw [hlE] at h0; obtain rfl := Option.some.inj h0
                obtain ⟨T₀, hT₀⟩ := hty
                exact hmatch2 _ hT₀)
            | some t' =>
              obtain ⟨T', hT', hleast'⟩ := hmatch2
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
              have hsz := rk_parts_size_le L.t
              rw [htp] at hsz
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsz
              have hp0 := Lemma.Ir.Typing.Ann.size_pos t0
              have hp1 := Lemma.Ir.Typing.Ann.size_pos t1
              have hcapS : stack.val.length < Usize.max := by omega
              step with rk_push_part TypesCloneTy_proof stack item l p0 hcapS as ⟨st1, hst1⟩
              have hopslen : item.ops.val.length = L.ops.length := by
                have := hit.2.2.1; rw [← this]; simp
              have hcapO : (alloc.vec.Vec.deref item.ops).val.length + 1 ≤ Usize.max := by
                rw [Lemma.Proofs.deref_val]; omega
              step with rk_cons_op hprep0 (alloc.vec.Vec.deref item.ops) hcapO as ⟨v, hv⟩
              have hcapS2 : st1.val.length < Usize.max := by rw [hst1]; simp; omega
              step as ⟨st2, hst2⟩
              have hvops : v.val.map (fun p => (p.1.val, p.2.val)) = (a0.rank, a0.layer) :: L.ops := by
                rw [hv, Lemma.Proofs.deref_val, hit.2.2.1]
              have hlt2 := wt_sum_lt item.expr.val [l.val, b.val] (by
                intro k hk
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl <;> assumption) (by simp; scalar_tac)
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hlt2
              refine ⟨fun h => absurd h (by simp), fun _ => ⟨[rkMk item (l, p0),
                { expr := b, ann := p1, scope := s1, ops := v }],
                [⟨el, L.Γ, L.ops, a0, t0⟩, ⟨eb, L.Γ.push (.elem E0), (a0.rank, a0.layer) :: L.ops, a1, t1⟩],
                by rw [hst2, hst1]; simp, ?_, ?_, ?_, ?_, ?_⟩⟩
              · exact .cons ⟨hel, hit.2.1, hit.2.2.1, hprep0, hΓWF, hf0, hs0⟩
                  (.cons ⟨heb, hS1, hvops, hprep1, hWF1, hf1, hs1⟩ .nil)
              · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
                omega
              · intro q hq
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl
                · simp only; omega
                · simp only [Scope.push, List.length_cons]; omega
              · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, rkMk]
                exact hlt2
              · rw [hR']
                have hex' := hex
                constructor
                · rintro ⟨hbl, hbb, hr, hrest⟩ q hq
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl
                  · exact hr
                  · obtain ⟨E1, h1, hty, hr2⟩ := hex.mp hrest
                    rw [hlE] at h1; obtain rfl := Option.some.inj h1
                    exact hr2
                · intro h
                  have h0 := h ⟨el, L.Γ, L.ops, a0, t0⟩ (by simp)
                  have h1 := h ⟨eb, L.Γ.push (.elem E0), (a0.rank, a0.layer) :: L.ops, a1, t1⟩ (by simp)
                  exact ⟨hc0.mp rfl, hc1.mp rfl, h0, E0, hTl, ⟨T', hleast'.1⟩, h1⟩
  · have hne : (i != 2#usize) = true := by simpa using hc
    simp only [hne, ↓reduceIte, spec_ok]
    refine ⟨fun _ hR => ?_, fun h => absurd h (by simp)⟩
    have := (rkP_body_iff hbo |>.mp hR)
    obtain ⟨al, ab, hp, -⟩ := this
    apply hc
    apply UScalar.eq_of_val_eq
    rw [hiv, hp]; rfl

end Lemma.Link
