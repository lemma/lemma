module
public import Proofs.Plan.RankingCons

/-! `check_body` of `engine/src/core/plan/ranking.rs`: the rule `body`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs SC.DiscoveryWriter

/-- The shape trees of an expression with two parts. -/
theorem rk_two_fits {P : Program} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L) {e0 e1 : Expr}
    (hp : L.e.parts = [e0, e1]) :
    ∃ t0 t1, L.t.parts = [t0, t1] ∧ Ann.Fits t0 e0 ∧ t0.size < nodeLimit ∧ Ann.Fits t1 e1 ∧
      t1.size < nodeLimit := by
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

theorem rk_check_body  {P : Program} {A : Annotations}
    {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp))) {ra : ir.annotations.Annotations} (hin : PlanInputs rp ra P A)
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L)
    (l b : Usize) (el eb : Expr) (hbo : L.e.bodyOp? = some (el, eb)) (hel : ExprRep rp.exprs.nodes.val l.val el)
    (heb : ExprRep rp.exprs.nodes.val b.val eb) (hl : l.val < item.expr.val)
    (hb : b.val < item.expr.val) (stack : alloc.vec.Vec plan.ranking.Item)
    (hS : stack.val.length + L.t.size ≤ nodeLimit) (hbn : L.Γ.binders.length + 1 < nodeLimit)
    (hon : L.ops.length + 1 < nodeLimit) (copies : RankCopies item) :
    ∃ r, Checks (fun inst state => plan.ranking.check_body inst state members rp ra item (l,b) stack) r ∧
      RkStep P A rp ra item L stack r := by
  have hbig := nodeLimit_room.1
  simp only [plan.ranking.check_body,uncurry]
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
    obtain ⟨c0, read0, hc0⟩ := spec_imp_exists hb0
    simp only [read0, bind_ok]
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
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨(false,stack), Checks.pure _, ?_⟩
      exact hfalse (fun h => by
        have := (hR'.mp h).1
        exact absurd (hc0.mpr this) (by simp))
    | true =>
      simp only [↓reduceIte]
      obtain ⟨c1, read1, hc1⟩ := spec_imp_exists hb1
      simp only [read1, bind_ok]
      cases c1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨(false,stack), Checks.pure _, ?_⟩
        exact hfalse (fun h => by
          have := (hR'.mp h).2.1
          exact absurd (hc1.mpr this) (by simp))
      | true =>
        simp only [↓reduceIte]
        obtain ⟨t0, t1, htp, hf0, hs0, hf1, hs1⟩ := rk_two_fits hit hep
        have henv : RkEnv rp ra P A item.scope L.Γ := ⟨hin, hit.2.2.2.2.1, hit.2.1⟩
        obtain ⟨o,call,writes,hmatch⟩ := tm_least_type_checked tyDec_tmNeeds hin
          (index := some members) (by intro t ht; cases ht; exact hMembers)
          item.scope l hit.2.2.2.2.1 hit.2.1 hel ⟨t0,hf0,hs0⟩ (by omega)
        change plan.typing.least_in (some members) rp item.scope none l = ok o at call
        have read := Checks.infer call writes
        have hΓWF := hit.2.2.2.2.1
        cases o with
        | none =>
          have hle := rk_list_element none none (Or.inl ⟨rfl, rfl⟩)
          obtain ⟨o1,elt,ho1⟩ := spec_imp_exists hle
          cases o1 with
          | none =>
            refine ⟨(false,stack),?_,?_⟩
            · apply read.thenCall
              case success =>
                intro M inst state mid h
                simp only [h,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,elt]
                rfl
              case failure =>
                intro M inst state reason mid h
                simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
              exact Checks.pure _
            exact hfalse (fun h => by
              obtain ⟨E, hT, -⟩ := (hR'.mp h).2.2.2
              exact hmatch _ hT)
          | some e1 => simp at ho1
        | some t =>
          obtain ⟨T, hT, hleast⟩ := hmatch
          have hle := rk_list_element (some t) (some T) (Or.inr ⟨t, T, rfl, rfl, hT⟩)
          obtain ⟨o1,elt,ho1⟩ := spec_imp_exists hle
          have hex := rk_body_exists (P := P) (A := A) (b := eb) hΓWF hleast
            ((a0.rank, a0.layer) :: L.ops) a1
          cases o1 with
          | none =>
            simp only [Option.bind_some] at ho1
            refine ⟨(false,stack),?_,?_⟩
            · apply read.thenCall
              case success =>
                intro M inst state mid h
                simp only [h,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,elt]
                rfl
              case failure =>
                intro M inst state reason mid h
                simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
              exact Checks.pure _
            exact hfalse (fun h => by
              obtain ⟨E, hT', hrest⟩ := (hR'.mp h).2.2.2
              obtain ⟨E0, h0, -⟩ := hex.mp ⟨E, hT', hrest⟩
              rw [ho1] at h0; cases h0)
          | some e1 =>
            obtain ⟨E0, hEe, hlE⟩ := ho1
            simp only [Option.bind_some] at hlE
            have hTl : Typed P L.Γ el (.list E0) := rkP_typed_listElem hΓWF hleast hlE
            have hWFE : Elem.WF P L.Γ.definition E0 := Typing.Typed.wf hTl hΓWF
            have hblen : item.scope.binders.val.length = L.Γ.binders.length := hit.2.1.2.length_eq
            obtain ⟨s1, hps1, hs1d, hs1b⟩ := rkB_push_scope item.scope
              (ir.syntax.Ty.Elem e1) (by omega)
            have child : Checks (fun inst state => inst.child_scope state item.scope (some (.Elem e1))) s1 := by
              have eq : s1 = ⟨item.scope.definition,s1.binders⟩ := by cases s1; simp only at hs1d; simp [hs1d]
              rw [eq]
              exact Checks.childScope hin.2.2.2.2.1.2.2.1 hΓWF hit.2.1 (by omega) _ s1.binders hs1b
            have hS1 : ScopeRep s1 (L.Γ.push (.elem E0)) :=
              ⟨by rw [hs1d]; exact hit.2.1.1, by rw [hs1b]; exact .cons hEe hit.2.1.2⟩
            have hWF1 : Scope.WF P (L.Γ.push (.elem E0)) := Typing.scopeWF_push hΓWF hWFE
            obtain ⟨o2,call2,writes2,hmatch2⟩ := tm_least_type_checked tyDec_tmNeeds hin
              (index := some members) (by intro t ht; cases ht; exact hMembers)
              s1 b hWF1 hS1 heb ⟨t1,hf1,hs1⟩ (by simp [Scope.push]; omega)
            change plan.typing.least_in (some members) rp s1 none b = ok o2 at call2
            have body := Checks.infer call2 writes2
            cases o2 with
            | none =>
              refine ⟨(false,stack),?_,?_⟩
              · apply read.thenCall
                case success =>
                  intro M inst state mid h
                  simp only [h,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,elt]
                  rfl
                case failure =>
                  intro M inst state reason mid h
                  simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
                apply child.thenCall
                case success =>
                  intro M inst state mid h
                  simp only [h,bind_ok,uncurry]
                  rfl
                case failure =>
                  intro M inst state reason mid h
                  simp [h,uncurry,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
                apply body.thenCall
                case success =>
                  intro M inst state mid h
                  simp only [h,bind_ok,uncurry,core.option.Option.is_none,Option.isNone_none,↓reduceIte]
                  rfl
                case failure =>
                  intro M inst state reason mid h
                  simp [h,uncurry,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
                exact Checks.pure _
              exact hfalse (fun h => by
                obtain ⟨E, hT', hrest⟩ := (hR'.mp h).2.2.2
                obtain ⟨E1, h0, hty, -⟩ := hex.mp ⟨E, hT', hrest⟩
                rw [hlE] at h0; obtain rfl := Option.some.inj h0
                obtain ⟨T₀, hT₀⟩ := hty
                exact hmatch2 _ hT₀)
            | some t' =>
              obtain ⟨T', hT', hleast'⟩ := hmatch2
              have hsz := rk_parts_size_le L.t
              rw [htp] at hsz
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsz
              have hp0 := Lemma.Ir.Typing.Ann.size_pos t0
              have hp1 := Lemma.Ir.Typing.Ann.size_pos t1
              have hcapS : stack.val.length < Usize.max := by omega
              obtain ⟨st1,push,hst1⟩ := rk_push_part stack item l p0 copies (by omega)
              have hopslen : item.ops.val.length = L.ops.length := by
                have := hit.2.2.1; rw [← this]; simp
              have hcapO : (alloc.vec.Vec.deref item.ops).val.length + 1 ≤ Usize.max := by
                rw [Lemma.Proofs.deref_val]; omega
              obtain ⟨rank, hr, hrank⟩ := hprep0.rank
              obtain ⟨layer, hl, hlayer⟩ := hprep0.layer
              obtain ⟨v,op,hv⟩ := spec_imp_exists (rk_cons_op (rank,layer) (alloc.vec.Vec.deref item.ops) hcapO)
              have ops := Checks.rankOps item.ops v (some (rank,layer)) op
                (by simp [hv,Lemma.Proofs.deref_val]) (by simp [hv,Lemma.Proofs.deref_val]; omega)
              obtain ⟨st2,slot,hst2⟩ := Checks.rankItem st1 { expr := b, ann := p1, scope := s1, ops := v }
                (by rw [hst1]; simp; omega) (by rw [hst1]; simp; omega)
              refine ⟨(true,st2),?_,?_⟩
              · apply read.thenCall
                case success =>
                  intro M inst state mid h
                  simp only [h,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,elt]
                  rfl
                case failure =>
                  intro M inst state reason mid h
                  simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
                apply child.thenCall
                case success =>
                  intro M inst state mid h
                  simp only [h,bind_ok,uncurry]
                  rfl
                case failure =>
                  intro M inst state reason mid h
                  simp [h,uncurry,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
                apply body.thenCall
                case success =>
                  intro M inst state mid h
                  simp only [h,bind_ok,uncurry,core.option.Option.is_none,Option.isNone_some, Bool.false_eq_true,↓reduceIte]
                  rfl
                case failure =>
                  intro M inst state reason mid h
                  simp [h,uncurry,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
                apply push.thenCall
                case success =>
                  intro M inst state mid h
                  simp only [h,bind_ok,uncurry,hr,hl]
                  rfl
                case failure =>
                  intro M inst state reason mid h
                  simp [h,uncurry,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
                apply ops.thenCall
                case success =>
                  intro M inst state mid h
                  simp only [h,bind_ok,uncurry]
                  rfl
                case failure =>
                  intro M inst state reason mid h
                  simp [h,uncurry,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
                apply slot.thenCall
                case success =>
                  intro M inst state mid h
                  simp only [h,bind_ok,uncurry]
                  rfl
                case failure =>
                  intro M inst state reason mid h
                  simp [h,uncurry,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
                exact Checks.pure _
              have hvops : v.val.map (fun p => (p.1.val, p.2.val)) = (a0.rank, a0.layer) :: L.ops := by
                simp [hv, Lemma.Proofs.deref_val, hit.2.2.1, hrank, hlayer]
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
    simp only [hne, ↓reduceIte]
    refine ⟨(false,stack),Checks.pure _,fun _ hR => ?_, fun h => absurd h (by simp)⟩
    have := (rkP_body_iff hbo |>.mp hR)
    obtain ⟨al, ab, hp, -⟩ := this
    apply hc
    apply UScalar.eq_of_val_eq
    rw [hiv, hp]; rfl

end Lemma.Link
