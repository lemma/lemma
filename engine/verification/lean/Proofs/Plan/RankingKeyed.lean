module
import Proofs.Heap.Bind
public import Proofs.Plan.RankingApplyCheck

/-! `check_keyed` of `engine/src/core/plan/ranking.rs`: the rule `keyed`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs SC.DiscoveryWriter

theorem rk_list_element (least : Option ir.syntax.Ty) (T0 : Option Ty)
    (hrep : (least = none ∧ T0 = none) ∨ ∃ t T', least = some t ∧ T0 = some T' ∧ TyRep t T') :
    plan.ranking.list_element least ⦃ o =>
      match o with
      | some e => ∃ E, ElemRep e E ∧ T0.bind rkListElem = some E
      | none => T0.bind rkListElem = none ⦄ := by
  unfold plan.ranking.list_element
  rcases hrep with ⟨rfl, rfl⟩ | ⟨t, T', rfl, rfl, hT⟩
  · simp
  · cases t with
    | Elem e =>
      cases T' with
      | elem E => simp [rkListElem]
      | list E => exact hT.elim
      | keyed s ps => exact hT.elim
    | List e =>
      cases T' with
      | list E => simp only [spec_ok]; exact ⟨E, hT, by simp [rkListElem]⟩
      | elem E => exact hT.elim
      | keyed s ps => exact hT.elim
    | Keyed s ps =>
      cases T' with
      | keyed S qs => simp only [spec_ok]; exact ⟨.inst S, hT.1, by simp [rkListElem]⟩
      | elem E => exact hT.elim
      | list E => exact hT.elim

/-- `list_element` of what `least_type` says of an operand is the least element type of the operand
(`Typed.LeastElem`), and nothing where it has none. -/
theorem rk_list_element_least {P : Program} {Γ : Scope} {l : Expr} (hΓ : Scope.WF P Γ)
    (o : Option ir.syntax.Ty)
    (h : match o with
      | some t => ∃ T, TyRep t T ∧ Typed.Least P Γ l T
      | none => ∀ T, ¬ Typed P Γ l T) :
    plan.ranking.list_element o ⦃ r =>
      match r with
      | some e => ∃ E, ElemRep e E ∧ Typed.LeastElem P Γ l E
      | none => ∀ E, ¬ Typed.LeastElem P Γ l E ⦄ := by
  unfold plan.ranking.list_element
  cases o with
  | none => simp only [spec_ok]; exact fun E hE => h _ hE.1
  | some t =>
    obtain ⟨T, hT, hL⟩ := h
    obtain ⟨hk, hn⟩ := rkP_leastElem hΓ hL
    cases t with
    | Elem e =>
      cases T with
      | elem E => simp only [spec_ok]; exact hn rfl
      | list E => exact hT.elim
      | keyed s ps => exact hT.elim
    | List e =>
      cases T with
      | list E => simp only [spec_ok]; exact ⟨E, hT, hk E rfl⟩
      | elem E => exact hT.elim
      | keyed s ps => exact hT.elim
    | Keyed s ps =>
      cases T with
      | keyed S qs => simp only [spec_ok]; exact ⟨.inst S, hT.1, hk _ rfl⟩
      | elem E => exact hT.elim
      | list E => exact hT.elim

theorem rk_check_keyed {P : Program} {A : Annotations}
    {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp))) {ra : ir.annotations.Annotations} (hin : PlanInputs rp ra P A)
    (hAll : AnnRepAll ra A)
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L)
    (x : Usize) (e' : Expr) (hE : L.e = .unique e' ∨ L.e = .index e')
    (hx : ExprRep rp.exprs.nodes.val x.val e') (node : ir.program.Node) (parts : Slice Usize)
    (view : parts.val.map (·.val) = nodeParts node)
    (hparts : List.Forall₂ (fun (w : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val w.val e)
      parts.val L.e.parts)
    (hlt : ∀ y ∈ parts.val, y.val < item.expr.val)
    (stack : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack.val.length + parts.val.length ≤ nodeLimit) (copies : RankCopies item)
    (hbn : L.Γ.binders.length < nodeLimit) :
    ∃ r, Checks (fun inst state => plan.ranking.check_keyed inst state (members,roots) rp ra item (x,node) stack) r ∧
      RkStep P A rp ra item L stack r := by
  unfold plan.ranking.check_keyed
  simp only [uncurry]
  obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
  rw [hi]
  simp only [bind_ok]
  have hep : L.e.parts = [e'] := by rcases hE with h | h <;> rw [h] <;> rfl
  let K : Finset Nat → Prop := fun s => ∀ d ∈ s, ∀ D, P.definitions[d]? = some D → ∀ k ∈ D.key,
    (A.member d k).rank < L.a.rank
  let X : Prop := ∃ (E : Elem) (s : Finset Nat), Typed.LeastElem P L.Γ e' E ∧ E.instDefs = some s ∧ K s
  have hRk : Ranked P A L.Γ L.ops L.e L.a ↔
      (L.a.parts.length = L.e.parts.length ∧ ∀ q ∈ L.a.parts, Ann.Below q L.a) ∧ X ∧
        ∀ p ∈ L.e.parts.zip L.a.parts, Ranked P A L.Γ L.ops p.1 p.2 := by
    rw [← rk_ranked_one (P := P) (A := A) (Γ := L.Γ) (ops := L.ops) (a := L.a) hep X]
    exact rkP_keyed_iff hE
  have hlen1 : parts.val.length = 1 := by
    have := hparts.length_eq; rw [hep] at this; simpa using this
  by_cases hc : i = 1#usize
  · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hpush := rk_push_parts_below hin.2.2.2.1 item L.a hit.2.2.2.1 node parts view stack hcap copies
    obtain ⟨⟨b,st1⟩,push,hb1,hb2⟩ := hpush
    by_cases hb : b = true
    · subst b
      have hfe := rk_part_fit hit hep
      obtain ⟨o,call,writes,hmatch⟩ := tm_least_type_checked tyDec_tmNeeds hin
        (index := some members) (by intro t ht; cases ht; exact hMembers)
        item.scope x hit.2.2.2.2.1 hit.2.1 hx hfe hbn
      change plan.typing.least_in (some members) rp item.scope none x = ok o at call
      have read := Checks.infer call writes
      suffices ∃ b, (do
          let elt ← plan.ranking.list_element o
          let ds ← match elt with
            | none => ok none
            | some e => plan.types.inst_defs e
          match ds with
          | none => ok false
          | some defs => do
            let ids ← plan.types.InstanceDefs.as_slice defs
            let rank ← plan.ann_rank ra item.ann
            plan.ranking.key_ranks_ok roots rp ra ids rank) = ok b ∧
          RkStep P A rp ra item L stack (b,st1) by
        obtain ⟨b,decision,step⟩ := this
        refine ⟨(b,st1),?_,step⟩
        apply push.thenCall
        case success =>
          intro M inst state mid h
          simp only [h,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,ite_true]
          rfl
        case failure =>
          intro M inst state reason mid h
          simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        apply read.thenCall (Checks.pure _)
        · intro M inst state mid h
          simp only [h,uncurry,bind_ok]
          obtain ⟨elt,part,rest⟩ := (HeapSpec.bind_eq_ok ..).mp decision
          rw [part,bind_ok]
          obtain ⟨ds,defs,post⟩ := (HeapSpec.bind_eq_ok ..).mp rest
          cases elt <;> simp only at defs ⊢ <;> rw [defs] <;> simp only [bind_ok]
          all_goals
            cases ds with
            | none =>
              simp at post
              simp [post]
            | some ids =>
              simp only at post
              obtain ⟨slice,view,tail⟩ := (HeapSpec.bind_eq_ok ..).mp post
              obtain ⟨rank,get,finish⟩ := (HeapSpec.bind_eq_ok ..).mp tail
              simp [view,get,finish]
        · intro M inst state reason mid h
          simp [h,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
      apply spec_imp_exists
      have hfin : ∀ (r : Bool × alloc.vec.Vec plan.ranking.Item), (r.1 = true ↔ X) → r.2 = st1 →
          RkStep P A rp ra item L stack r := by
        intro r hr1 hr2
        exact rk_step_core hit X parts.val parts.property hparts hlt
          ⟨⟨fun h => ⟨hb1.mp rfl, hr1.mp h⟩, fun h => hr1.mpr h.2⟩, fun h => by
            obtain ⟨refs, hrefs, hs⟩ := hb2 rfl
            exact ⟨refs, hrefs, by rw [hr2]; exact hs⟩⟩ hRk
      cases o with
      | none =>
        have hnone := hmatch
        have hle := rk_list_element none none (Or.inl ⟨rfl, rfl⟩)
        step with hle as ⟨o1, ho1⟩
        cases o1 with
        | none =>
          simp only [bind_ok, spec_ok]
          refine hfin (false, st1) ⟨fun h => absurd h (by simp), fun h => ?_⟩ rfl
          obtain ⟨E, s, hT, -, -⟩ := h
          exact (hnone _ hT.1).elim
        | some e1 => simp at ho1
      | some t =>
        obtain ⟨T, hT, hleast⟩ := hmatch
        have hle := rk_list_element (some t) (some T) (Or.inr ⟨t, T, rfl, rfl, hT⟩)
        step with hle as ⟨o1, ho1⟩
        have hw := rkP_keyed_witness (K := K) hit.2.2.2.2.1 hleast
        cases o1 with
        | none =>
          simp only [Option.bind_some] at ho1
          simp only [bind_ok, spec_ok]
          refine hfin (false, st1) ⟨fun h => absurd h (by simp), fun h => ?_⟩ rfl
          obtain ⟨E0, s0, h0, -⟩ := hw.mp h
          rw [ho1] at h0; cases h0
        | some e1 =>
          obtain ⟨E, hEe, hlE⟩ := ho1
          simp only [Option.bind_some] at hlE
          obtain ⟨o2, ho2, hm2⟩ := TypesInstDefs_proof e1 E hEe
          dsimp only
          rw [ho2]
          simp only [bind_ok]
          cases o2 with
          | none =>
            simp only [spec_ok]
            refine hfin (false, st1) ⟨fun h => absurd h (by simp), fun h => ?_⟩ rfl
            obtain ⟨E0, s0, h0, h1, -⟩ := hw.mp h
            rw [hlE] at h0; obtain rfl := Option.some.inj h0
            rw [hm2] at h1; cases h1
          | some defs =>
            obtain ⟨S, hS, v, read, hSrep⟩ := hm2
            simp only [read, bind_ok]
            obtain ⟨i1, hi1, hi1v⟩ := hit.2.2.2.1.rank
            rw [hi1]
            simp only [bind_ok]
            have hkr := rk_key_ranks_ok hin.1 hAll hRoots (alloc.vec.Vec.deref v) i1
            step with hkr as ⟨b1, hb1'⟩
            have hXK : X ↔ K S := by
              refine hw.trans ?_
              constructor
              · rintro ⟨E0, s0, h0, h1, hk⟩
                rw [hlE] at h0; obtain rfl := Option.some.inj h0
                rw [hS] at h1; obtain rfl := Option.some.inj h1
                exact hk
              · intro hk; exact ⟨E, S, hlE, hS, hk⟩
            have hKv : K S ↔ ∀ y ∈ v.val, ∀ D, P.definitions[y.val]? = some D → ∀ k ∈ D.key,
                (A.member y.val k).rank < i1.val := by
              rw [hi1v]
              constructor
              · intro h y hy D hD k hk
                refine h y.val ?_ D hD k hk
                rw [hSrep.2.2]; simp [ids]; exact ⟨y, hy, rfl⟩
              · intro h d hd D hD k hk
                rw [hSrep.2.2] at hd
                simp only [ids, List.mem_toFinset, List.mem_map] at hd
                obtain ⟨y, hy, rfl⟩ := hd
                exact h y hy D hD k hk
            refine hfin (b1, st1) ?_ rfl
            simp only [Lemma.Proofs.deref_val] at hb1'
            rw [hb1', ← hKv, hXK]
    · have fail : b = false := by simpa using hb
      subst b
      refine ⟨(false,st1),push.thenCall (Checks.pure _) ?_ ?_,?_⟩
      · intro M inst state mid h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason mid h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      exact rk_step_core hit X parts.val parts.property hparts hlt
        ⟨⟨fun h => absurd h (by simp), fun h => absurd (hb1.mpr h.1) hb⟩, fun h => absurd h (by simp)⟩ hRk
  · have hne : (i != 1#usize) = true := by simpa using hc
    simp only [hne, ↓reduceIte]
    refine ⟨(false,stack),Checks.pure _,?_⟩
    refine ⟨fun _ hR => ?_, fun h => absurd h (by simp)⟩
    have := (hRk.mp hR).1.1
    apply hc
    apply UScalar.eq_of_val_eq
    rw [hiv, this, hep]; rfl

end Lemma.Link
