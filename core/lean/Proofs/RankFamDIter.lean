module
public import Proofs.RankFamDLogic
public import Proofs.TypeSound.FR_IterSeek

/-! Rank preservation for the list operators with a body: `map`, `filter` and `sort`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The operator that binds the binders of an occurrence in a scope with an operator is an
occurrence one scope out; the scope of the occurrence is that one extended by the element type of the
operand. -/
theorem OccR.scopeD {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {x : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow x a) {op : Expr} {oe' : List Expr} (hoe : oe = op :: oe') :
    ∃ (Γ' : Scope) (ns' : List Nat) (ops' : List (Nat × Nat)) (a_op al ab : Ann) (l b : Expr)
      (E : Elem), OccR P A d Γ' ns' ops' oe' ow op a_op ∧ op.bodyOp? = some (l, b) ∧
      a_op.parts = [al, ab] ∧ Typed P Γ' l (.list E) ∧ Γ = Γ'.push (.elem E) ∧ ns = 0 :: ns' := by
  induction h generalizing op oe' with
  | member => simp at hoe
  | size => simp at hoe
  | sizeOf => simp at hoe
  | part _ _ _ _ ih => exact ih hoe
  | operand _ _ _ ih => exact ih hoe
  | body ho hb hp hT hty hrb ih =>
    simp only [List.cons.injEq] at hoe
    obtain ⟨rfl, rfl⟩ := hoe
    exact ⟨_, _, _, _, _, _, _, _, _, ho, hb, hp, hT, rfl, rfl⟩
  | fallback _ _ ih => exact ih hoe

namespace RankFamD

theorem extend_operators (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).operators = op :: Φ.operators := by cases Φ; rfl

theorem extend_binders (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).binders = t :: Φ.binders := by cases Φ; rfl

theorem extend_instance (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).instance = Φ.instance := by cases Φ; rfl

theorem extend_owner (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).owner = Φ.owner := by cases Φ; rfl

theorem extend_outside_zero (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).outside 0 = Φ := by cases Φ; rfl

theorem extend_outside_succ (Φ : Frame) (op : Expr) (t : Thunk) (j k : Nat) :
    (Φ.extend op t j).outside (k + 1) = Φ.outside k := by cases Φ; rfl

/-- The frame of an element: closed, given that the thunks of the operand are good and the frame of
the operator is closed. -/
theorem iter_common {c : Ctx} {A : Annotations} {L : Limits} {M : Memo} {Φ : Frame}
    {e l b : Expr} {v : Value} {ts : List Thunk} (hS : Setup c A L)
    (hb : e.bodyOp? = some (l, b)) (hnt : ¬ (⟨Φ, e⟩ : Place).Term c)
    (hF : FramedR c A ⟨Φ, e⟩) (hM : MemoR c A M) (hm : M ⟨Φ, l⟩ = some (.val v))
    (hva : v.asList? = some ts) :
    ∃ S' : Frame → Prop, (∀ Ψ, S' Ψ → FrameClosed c A S' Ψ) ∧ S' Φ ∧
      (∀ t ∈ ts, ThunkRk c A S' ⟨Φ, e⟩ t) ∧
      ∀ t ∈ ts, ∀ j, PlaceRk c A S' ⟨Φ.extend e t j, b⟩ ∧
        c.Lower A ⟨Φ.extend e t j, b⟩ ⟨Φ, e⟩ := by
  obtain ⟨hG, hT, hTy, S0, hΦ0, cl0⟩ := hF
  have hR := hS.planned.haccepted.hranked
  obtain ⟨S1, cl1, hv1⟩ := (hM _ _ hm).2.2 v rfl
  have hlow : c.Lower A ⟨Φ, l⟩ ⟨Φ, e⟩ := Ctx.lower_operand' hS hb hT hnt
  have hmo : ∀ π o, M π = some o → OkO c A π o := fun π o h => (hM π o h).2.1
  have hth : ∀ t ∈ ts, ThunkRk c A S1 ⟨Φ, l⟩ t := valRk_asList hv1 hva
  let S' : Frame → Prop := fun Ψ => S0 Ψ ∨ S1 Ψ ∨ ∃ t ∈ ts, ∃ j, Ψ = Φ.extend e t j
  have s0 : ∀ Ψ, S0 Ψ → S' Ψ := fun _ h => Or.inl h
  have s1 : ∀ Ψ, S1 Ψ → S' Ψ := fun _ h => Or.inr (Or.inl h)
  have hext : ∀ t ∈ ts, ∀ j, S' (Φ.extend e t j) := fun t ht j => Or.inr (Or.inr ⟨t, ht, j, rfl⟩)
  have hcl : ∀ Ψ, S' Ψ → FrameClosed c A S' Ψ := by
    intro Ψ hΨ
    rcases hΨ with h | h | ⟨t, ht, j, rfl⟩
    · exact FrameClosed.mono s0 (cl0 Ψ h)
    · exact FrameClosed.mono s1 (cl1 Ψ h)
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := cl0 Φ hΦ0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k e' Φ' hk
        rw [extend_binders] at hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          have := hth t ht
          rw [hk] at this
          cases this with
          | pending hp hl' =>
            refine ⟨PlaceRk.mono s1 hp, ?_⟩
            intro op l' b' hop hb'
            rw [extend_operators] at hop
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
            subst hop
            rw [hb] at hb'
            simp only [Option.some.injEq, Prod.mk.injEq] at hb'
            obtain ⟨rfl, rfl⟩ := hb'
            rw [extend_outside_zero]
            exact hl'
        | succ k =>
          simp only [List.getElem?_cons_succ] at hk
          obtain ⟨hp, hl'⟩ := c1 k e' Φ' hk
          refine ⟨PlaceRk.mono s0 hp, ?_⟩
          intro op l' b' hop hb'
          rw [extend_operators] at hop
          simp only [List.getElem?_cons_succ] at hop
          rw [extend_outside_succ]
          exact hl' op l' b' hop hb'
      · intro l' e' Φ' hk
        rw [extend_instance] at hk ⊢
        obtain ⟨hp, hr⟩ := c2 l' e' Φ' hk
        exact ⟨PlaceRk.mono s0 hp, hr⟩
      · intro k v' hk op l' b' hop hb'
        rw [extend_binders] at hk
        rw [extend_operators] at hop
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hop
          subst hop
          have := hth t ht
          rw [hk] at this
          cases this with
          | ready hv' =>
            rw [hb] at hb'
            simp only [Option.some.injEq, Prod.mk.injEq] at hb'
            obtain ⟨rfl, rfl⟩ := hb'
            rw [extend_outside_zero]
            exact valRk_mono s1 (fun _ h => h) hv'
        | succ k =>
          simp only [List.getElem?_cons_succ] at hk hop
          rw [extend_outside_succ]
          exact valRk_mono s0 (fun _ h => h) (c3 k v' hk op l' b' hop hb')
      · intro l' fb v' hk
        rw [extend_instance] at hk ⊢
        exact valRk_mono s0 (fun _ h => h) (c4 l' fb v' hk)
      · rw [extend_instance]; exact c5
      · rw [extend_instance]; exact c6
      · rw [extend_instance]; exact c7
      · intro x d Γ ns ops a hd hocc
        rw [extend_instance] at hd
        rw [extend_operators, extend_owner] at hocc
        obtain ⟨Γ', ns', ops', a_op, al, ab, l', b', E, ho, hb', hp, hT', rfl, rfl⟩ :=
          hocc.scopeD rfl
        rw [hb] at hb'
        simp only [Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        have hFT : FrameTy c.prog A Φ Γ' ns' := c8 e d Γ' ns' ops' a_op hd ho
        have H : LocalHyp c A L M Φ Γ' ns' := ⟨hS, hFT, OkO.sound hmo, OkO.lit hmo⟩
        have hbo : e.bodyOp? = some (l, b) := hb
        have hocL : Occ c.prog A d Γ' ns' l al := Occ.operand ho.toOcc hbo hp
        have hv : ValTy c.prog A Φ v (.list E) al.length :=
          H.sound _ _ hm d Γ' al ns' _ H.frame hocL hT'
        exact FIter.body_frame infra (op := e) H hT' hv hva t ht j
  refine ⟨S', hcl, s0 _ hΦ0, fun t ht => ?_, fun t ht j => ?_⟩
  · have := hth t ht
    exact thunkRk_mono s1 (lower_up hlow) this
  · have hlowb : c.Lower A ⟨Φ.extend e t j, b⟩ ⟨Φ, e⟩ := Ctx.lower_body' hS hb t j hT hnt
    obtain ⟨r0, l0, d, Γ, ns, ops, a, hd, hocc, hm0⟩ := hT
    obtain ⟨ab, htd, -⟩ := Ctx.tied_body hR hd hocc hb
      (hocc.operand_not_sizeOf hS hb).2 t j
    refine ⟨⟨⟨_, _, htd⟩, ?_, hext t ht j⟩, hlowb⟩
    exact (hcl _ (hext t ht j)).2.2.2.2.2.2.2

/-- The operand place of a framed and ranked list operator is framed and ranked. -/
theorem operand_framedR {c : Ctx} {A : Annotations} {L : Limits} {Φ : Frame} {e l b : Expr}
    (hS : Setup c A L) (hb : e.bodyOp? = some (l, b)) (hF : FramedR c A ⟨Φ, e⟩)
    (hG : FramedG c A ⟨Φ, l⟩) : FramedR c A ⟨Φ, l⟩ := by
  obtain ⟨-, hT, hTy, hFr⟩ := hF
  obtain ⟨r0, l0, d, Γ, ns, ops, a, hd, hocc, hm⟩ := hT
  obtain ⟨al, ht, -⟩ := Ctx.tied_operand hS.planned.haccepted.hranked hd hocc hb
    (hocc.operand_not_sizeOf hS hb).1
  exact ⟨hG, ⟨_, _, ht⟩, hTy, hFr⟩

/-- A list operator that has the list of its operand: the places it reads are framed and ranked, and
its value is a list of elements of the operand and of the bodies in the frames of elements. -/
theorem iter_gen {c : Ctx} {A : Annotations} {L : Limits} {M : Memo} {Φ : Frame} {e l b : Expr}
    {rs : List Place} {o : Outcome} {v : Value} {ts : List Thunk} (hS : Setup c A L)
    (hb : e.bodyOp? = some (l, b)) (hns : ∀ m u, e ≠ .sizeOf m u)
    (hnt : ¬ (⟨Φ, e⟩ : Place).Term c) (hF : FramedR c A ⟨Φ, e⟩) (hM : MemoR c A M)
    (hstep : Step c M ⟨Φ, e⟩ rs o) (hm : M ⟨Φ, l⟩ = some (.val v)) (hva : v.asList? = some ts)
    (hreads : ∀ r ∈ rs, r = ⟨Φ, l⟩ ∨ ∃ t ∈ ts, ∃ j, r = ⟨Φ.extend e t j, b⟩)
    (hvals : ∀ v', o = .val v' → ∃ us : List Thunk, v' = .list us ∧
      ∀ t ∈ us, t ∈ ts ∨ ∃ t0 ∈ ts, ∃ j, t = .pending b (Φ.extend e t0 j)) :
    (∀ r ∈ rs, FramedR c A r) ∧ RankV c A ⟨Φ, e⟩ o := by
  obtain ⟨S', hcl, hΦ, hthunks, hbody⟩ := iter_common hS hb hnt hF hM hm hva
  have hG' := framedG_reads hS hF.1 hns hM hstep
  refine ⟨?_, ?_⟩
  · intro r hr
    rcases hreads r hr with rfl | ⟨t, ht, j, rfl⟩
    · exact operand_framedR hS hb hF (hG' _ hr)
    · obtain ⟨hp, -⟩ := hbody t ht j
      exact ⟨hG' _ hr, hp.1, hp.2.1, S', hp.2.2, hcl⟩
  · intro v' hv'
    obtain ⟨us, rfl, hus⟩ := hvals v' hv'
    refine ⟨S', hcl, .list fun t ht => ?_⟩
    rcases hus t ht with h | ⟨t0, ht0, j, rfl⟩
    · exact hthunks t h
    · obtain ⟨hp, hl⟩ := hbody t0 ht0 j
      exact .pending hp hl

end RankFamD

open RankFamD

theorem rankFam_iter : RankFam Fam.iter := by
  intro c A L M Φ e rs o hS hfam hF hM hlow hstep
  have hns : ∀ m u, e ≠ .sizeOf m u := by
    intro m u h; subst h; exact hfam
  have hnone : ∀ {l b : Expr}, e.bodyOp? = some (l, b) → ∀ {o' : Outcome},
      M ⟨Φ, l⟩ = some o' → o'.NoValue → rs = [⟨Φ, l⟩] → o = o' →
      (∀ r ∈ rs, FramedR c A r) ∧ RankV c A ⟨Φ, e⟩ o := by
    intro l b hb o' hm hn hrs ho
    refine ⟨?_, ?_⟩
    · intro r hr
      rw [hrs] at hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact operand_framedR hS hb hF (framedG_reads hS hF.1 hns hM hstep _ (by rw [hrs]; simp))
    · intro v hv
      subst ho
      exact absurd hv (hn v)
  cases e with
  | map l bd =>
    have hb : (Expr.map l bd).bodyOp? = some (l, bd) := rfl
    have hnt : ¬ (⟨Φ, .map l bd⟩ : Place).Term c := by simp [Place.Term]
    have hst := hstep
    cases hstep with
    | @map _ _ _ ts _ hm hva =>
      refine iter_gen hS hb hns hnt hF hM hst hm hva ?_ ?_
      · intro r hr; simp only [List.mem_singleton] at hr; exact Or.inl hr
      · intro v' hv'
        simp only [Outcome.val.injEq] at hv'
        subst hv'
        refine ⟨_, rfl, ?_⟩
        intro t ht
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
        exact Or.inr ⟨ts[i], List.getElem_mem hi, i + 1, rfl⟩
    | mapNone hm hn => exact hnone hb hm hn rfl rfl
  | filter l cd =>
    have hb : (Expr.filter l cd).bodyOp? = some (l, cd) := rfl
    have hnt : ¬ (⟨Φ, .filter l cd⟩ : Place).Term c := by simp [Place.Term]
    have hst := hstep
    cases hstep with
    | filter hm hva hG hs =>
      rename_i ts os
      refine iter_gen hS hb hns hnt hF hM hst hm hva ?_ ?_
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Or.inl rfl
        · obtain ⟨t, ht, j, rfl⟩ := FRIterSeek.elementPlaces_mem hr
          exact Or.inr ⟨t, ht, j, rfl⟩
      · intro v' hv'
        rcases FIter.strict_cases hs with ⟨S, hS', rfl⟩ | ⟨vs, -, hvs⟩
        · simp at hv'
        · simp only [Option.some.injEq] at hvs
          subst hvs
          simp only [Outcome.val.injEq] at hv'
          subst hv'
          exact ⟨_, rfl, fun t ht => Or.inl (FIter.keep_mem ht)⟩
    | filterNone hm hn => exact hnone hb hm hn rfl rfl
  | sort l ky dir =>
    have hb : (Expr.sort l ky dir).bodyOp? = some (l, ky) := rfl
    have hnt : ¬ (⟨Φ, .sort l ky dir⟩ : Place).Term c := by simp [Place.Term]
    have hst := hstep
    cases hstep with
    | sort hm hva hG hs =>
      rename_i ts os
      refine iter_gen hS hb hns hnt hF hM hst hm hva ?_ ?_
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Or.inl rfl
        · obtain ⟨t, ht, j, rfl⟩ := FRIterSeek.elementPlaces_mem hr
          exact Or.inr ⟨t, ht, j, rfl⟩
      · intro v' hv'
        rcases FIter.strict_cases hs with ⟨S, hS', rfl⟩ | ⟨vs, -, hvs⟩
        · simp at hv'
        · simp only [Option.some.injEq] at hvs
          subst hvs
          simp only [Outcome.val.injEq] at hv'
          subst hv'
          exact ⟨_, rfl, fun t ht => Or.inl (FIter.sortThunks_mem ht)⟩
    | sortNone hm hn => exact hnone hb hm hn rfl rfl
  | _ => exact hfam.elim

end Lemma.Ir
