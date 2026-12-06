module
public import Proofs.QueryRankStatic

/-! Part R of the finite world (`sim_plan.md` section F): the fields `operand`, `body` and `element`
of `RankedWorld` for good places, with the operator of a binder in the frame outside it and its
scope. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The operator of a binder, with its scope -/

theorem OccR.nearestW {P : Program} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) {op : Expr} {oe' : List Expr} (hoe : oe = op :: oe') :
    ∃ (Γ' : Scope) (ns' : List Nat) (ops' : List (Nat × Nat)) (a_op al ab : Ann) (l b : Expr)
      (E : Elem), OccR P A d Γ' ns' ops' oe' ow op a_op ∧ op.bodyOp? = some (l, b) ∧
      a_op.parts = [al, ab] ∧ ops = (al.rank, al.layer) :: ops' ∧ Γ = Γ'.push (.elem E) ∧
      ns = 0 :: ns' := by
  induction h generalizing oe' op with
  | member => simp at hoe
  | size => simp at hoe
  | sizeOf => simp at hoe
  | part _ _ _ _ ih => exact ih hoe
  | operand _ _ _ ih => exact ih hoe
  | body ho hb hp _ _ _ _ =>
    simp only [List.cons.injEq] at hoe
    obtain ⟨rfl, rfl⟩ := hoe
    exact ⟨_, _, _, _, _, _, _, _, _, ho, hb, hp, rfl, rfl, rfl⟩
  | fallback _ _ ih => exact ih hoe

/-- The `k`-th operator of an occurrence, in the scope outside it: the binders after the `k`-th. -/
theorem OccR.operatorAtW {P : Program} :
    ∀ (k : Nat) {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e : Expr} {a : Ann} (_ : OccR P A d Γ ns ops oe ow e a) {op : Expr},
      oe[k]? = some op →
      ∃ (Γ' : Scope) (ns' : List Nat) (ops' : List (Nat × Nat)) (a_op al ab : Ann) (l b : Expr),
        OccR P A d Γ' ns' ops' (oe.drop (k + 1)) ow op a_op ∧ op.bodyOp? = some (l, b) ∧
        a_op.parts = [al, ab] ∧ ops[k]? = some (al.rank, al.layer) ∧
        Γ'.definition = Γ.definition ∧ Γ'.binders = Γ.binders.drop (k + 1) ∧ ns' = ns.drop (k + 1)
  | 0, _, _, _, _, oe, _, _, _, h, op, hk => by
    cases oe with
    | nil => simp at hk
    | cons x tl =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      obtain ⟨Γ', ns', ops', a_op, al, ab, l, b, E, h1, h2, h3, h4, h5, h6⟩ := OccR.nearestW h rfl
      subst h4 h5 h6
      exact ⟨Γ', ns', ops', a_op, al, ab, l, b, h1, h2, h3, by simp, rfl, by simp [Scope.push], by simp⟩
  | k + 1, _, _, _, _, oe, _, _, _, h, op, hk => by
    cases oe with
    | nil => simp at hk
    | cons x tl =>
      simp only [List.getElem?_cons_succ] at hk
      obtain ⟨Γ', ns', ops', a_op, al, ab, l, b, E, h1, h2, h3, h4, h5, h6⟩ := OccR.nearestW h rfl
      obtain ⟨Γ'', ns'', ops'', a_op', al', ab', l', b', g1, g2, g3, g4, g5, g6, g7⟩ :=
        OccR.operatorAtW k h1 hk
      subst h4 h5 h6
      exact ⟨Γ'', ns'', ops'', a_op', al', ab', l', b', g1, g2, g3, by simp [g4], by simp [g5, Scope.push],
        by simp [g6, Scope.push], by simp [g7]⟩

theorem drop_zip' {α β : Type} (l : List α) (l' : List β) (n : Nat) :
    (l.zip l').drop n = (l.drop n).zip (l'.drop n) := by
  induction l generalizing l' n with
  | nil => simp
  | cons x xs ih => cases l' <;> cases n <;> simp [ih]

/-- A well-typed frame without its nearest binders is well typed for the scope without them. -/
theorem frameW_drop {P : Program} {Φ : Frame} {Γ : Scope} {ns : List Nat}
    (hΦ : FrameTyW P A Φ Γ ns) (n : Nat) :
    FrameTyW P A (.mk Φ.instance (Φ.bound.drop n) Φ.owner) ⟨Γ.definition, Γ.binders.drop n⟩
      (ns.drop n) := by
  cases hΦ with
  | mk hw hi hd hl hn hb hz =>
    refine FrameTyW.mk ?_ hi hd ?_ ?_ ?_ ?_
    · intro T hT
      exact hw T (List.mem_of_mem_drop hT)
    · show (Φ.bound.drop n).length = (Γ.binders.drop n).length
      simp [hl]
    · simp [hn]
    · intro p hp hp0
      simp only [Frame.bound] at hp
      rw [← drop_zip', ← drop_zip'] at hp
      exact TS.thunkTyW_frame (Φ := Φ) (Φ' := .mk Φ.instance (Φ.bound.drop n) Φ.owner) (Or.inl rfl) (hb p (List.mem_of_mem_drop hp) hp0)
    · intro p hp hp0 E hE
      simp only [Frame.bound] at hp
      rw [← drop_zip', ← drop_zip'] at hp
      exact TS.thunkTyW_frame (Φ := Φ) (Φ' := .mk Φ.instance (Φ.bound.drop n) Φ.owner) (Or.inl rfl) (hz p (List.mem_of_mem_drop hp) hp0 E hE)

/-! ## Good places -/

theorem _root_.Lemma.Ir.GoodP.inv {π : Place} (h : GoodP w A π) : (∃ r l, TiedW w A π r l) ∧ GoodF w A π.frame := by
  cases h with
  | mk ht hf => exact ⟨ht, hf⟩

/-- A place that is no application and no `given` is no leaf. -/
theorem not_leaf {π : Place} (h : ∀ f n args, π.expr ≠ .apply f n args) (hg : ¬ π.expr.IsGiven) :
    ¬ LeafW w π := by
  rintro (⟨f, n, args, he⟩ | ⟨l, fb, D, m, dd, he, -⟩)
  · exact h _ _ _ he
  · exact hg (by rw [he]; simp [Expr.IsGiven])

/-- A binder of a frame, one further out in the frame extended by a binder, is good. -/
theorem _root_.Lemma.Ir.GoodB.cons {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k : Nat}
    {t : Thunk} {j : Nat} {op : Expr} (x : (Thunk × Nat) × Expr) (h : GoodB w A i bs ow k t j op) :
    GoodB w A i (x :: bs) ow (k + 1) t j op := by
  cases h with
  | zero hb hg => exact GoodB.zero (i := i) (bs := x :: bs) (ow := ow) (k := k + 1) hb hg
  | pos hb hj ht => exact GoodB.pos (i := i) (bs := x :: bs) (ow := ow) (k := k + 1) hb hj ht

/-- A good frame extended at the position `0` by the list operand of the operator, a good place. -/
theorem goodF_extend_zero {Φ : Frame} {e l b : Expr} (hF : GoodF w A Φ)
    (hb : e.bodyOp? = some (l, b)) (hg : GoodP w A ⟨Φ, l⟩) :
    GoodF w A (Φ.extend e (.pending l Φ) 0) := by
  rcases Φ with ⟨i, bs, ow⟩
  cases hF with
  | mk hi hbs =>
    refine GoodF.mk hi ?_
    intro k t j op hk
    cases k with
    | zero =>
      simp only [Frame.bound, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hk
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
      exact GoodB.zero (i := i) (bs := ((Thunk.pending l (Frame.mk i bs ow), 0), e) :: bs) (ow := ow)
        (k := 0) hb hg
    | succ k =>
      simp only [Frame.bound, List.getElem?_cons_succ] at hk
      exact GoodB.cons _ (hbs k t j op hk)

/-- `RankedWorld.operand`: the list that a good place reads as a list operand, a pick or a key, in its
frame, is good and below it. -/
theorem ranked_operand (H : TS.Hyp w A L) {Φ : Frame} {e l : Expr} (hg : GoodP w A ⟨Φ, e⟩)
    (he : e.bodyOp?.map (·.1) = some l ∨ e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l) :
    GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩ := by
  obtain ⟨ht, hF⟩ := hg.inv
  have hfin : ((∃ r l', TiedW w A ⟨Φ, l⟩ r l') ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩) →
      GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩ := fun h => ⟨GoodP.mk h.1 hF, h.2⟩
  have hbody : ∀ b, e.bodyOp? = some (l, b) → GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩ :=
    fun b hb => hfin (operand_lt H hb ht (not_leaf (fun f n args h => by subst h; simp [Expr.bodyOp?] at hb)
      (by cases e <;> simp_all [Expr.bodyOp?, Expr.IsGiven])))
  have hpart : l ∈ e.parts → e.bodyOp? = none → ¬ e.IsGiven → (∀ m u, e ≠ .sizeOf m u) →
      (∀ f n args, e ≠ .apply f n args) → GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩ :=
    fun hp hn hgv hs ha => hfin (part_lt H hp hn hgv hs ht (not_leaf ha hgv))
  rcases he with h | h | h | h
  · obtain ⟨⟨l', b⟩, hb, hl⟩ := Option.map_eq_some_iff.mp h
    simp only at hl
    subst hl
    exact hbody b hb
  · cases e with
    | first x =>
      simp only [Expr.picksFrom?, Option.some.injEq] at h
      subst h
      exact hpart (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) (by simp) (by simp)
    | last x =>
      simp only [Expr.picksFrom?, Option.some.injEq] at h
      subst h
      exact hpart (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) (by simp) (by simp)
    | lookup x ks =>
      simp only [Expr.picksFrom?, Option.some.injEq] at h
      subst h
      exact hpart (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) (by simp) (by simp)
    | find x c =>
      simp only [Expr.picksFrom?, Option.some.injEq] at h
      subst h
      exact hbody c rfl
    | _ => simp [Expr.picksFrom?] at h
  · subst h
    exact hpart (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) (by simp) (by simp)
  · subst h
    exact hpart (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) (by simp) (by simp)

/-- `RankedWorld.body`: the body of a good list operator at the unknown element is good and below
it. -/
theorem ranked_body (H : TS.Hyp w A L) {Φ : Frame} {e l b : Expr} (hg : GoodP w A ⟨Φ, e⟩)
    (hb : e.bodyOp? = some (l, b)) :
    GoodP w A ⟨Φ.extend e (.pending l Φ) 0, b⟩ ∧ μ w A ⟨Φ.extend e (.pending l Φ) 0, b⟩ < μ w A ⟨Φ, e⟩ := by
  obtain ⟨ht, hF⟩ := hg.inv
  have hl := (ranked_operand H hg (l := l) (Or.inl (by simp [hb]))).1
  have h := body_lt H hb ht (not_leaf (fun f n args h => by subst h; simp [Expr.bodyOp?] at hb)
    (by cases e <;> simp_all [Expr.bodyOp?, Expr.IsGiven]))
  exact ⟨GoodP.mk h.1 (goodF_extend_zero hF hb hl), h.2⟩

/-- `RankedWorld.element`: the list that a binder of a good place at the position `0` is bound to is
good and below it: the binder is not below its list operand (`Ranked.binder`), in the frame outside,
which has fewer binders. -/
theorem ranked_element (H : TS.Hyp w A L) {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}
    (hg : GoodP w A ⟨Φ, .binder k⟩) (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) :
    GoodP w A ⟨Ψ, l⟩ ∧ μ w A ⟨Ψ, l⟩ < μ w A ⟨Φ, .binder k⟩ := by
  have hR := H.setup.planned.haccepted.hranked
  obtain ⟨ht, hF⟩ := hg.inv
  rcases Φ with ⟨i, bs, ow⟩
  have hk' : bs[k]? = some ((.pending l Ψ, 0), op) := hk
  have hop : (Frame.mk i bs ow).operators[k]? = some op := by
    show (bs.map (·.2))[k]? = some op
    rw [List.getElem?_map, hk']
    rfl
  cases hF with
  | mk hi hbs =>
  have hB := hbs k _ _ _ hk
  generalize hT : (Thunk.pending l Ψ) = T at hB
  cases hB with
  | pos hb hj _ => exact (hj rfl).elim
  | zero hb hgl =>
  simp only [Thunk.pending.injEq] at hT
  obtain ⟨rfl, rfl⟩ := hT
  refine ⟨hgl, mu_lt ht (not_leaf (by simp) (by simp [Expr.IsGiven])) fun r l' h => ?_⟩
  obtain ⟨d, Γ, ns, ops, a, hd, hocc, hFT, h1, h2⟩ := tiedW_inv (by simp) h
  obtain ⟨Γ', ns', ops', a_op, al, ab, l₀, b₀, g1, g2, g3, g4, g5, g6, g7⟩ :=
    OccR.operatorAtW k hocc hop
  rw [hb] at g2
  simp only [Option.some.injEq, Prod.mk.injEq] at g2
  obtain ⟨rfl, rfl⟩ := g2
  have hrk := (hocc.ranked hR).binder_inv g4
  have hΓ : Γ' = ⟨Γ.definition, Γ.binders.drop (k + 1)⟩ := by
    cases Γ'; simp only at g5 g6; subst g5 g6; rfl
  subst hΓ g7
  have hFo : FrameTyW w.ctx.prog A (outside i bs ow k) ⟨Γ.definition, Γ.binders.drop (k + 1)⟩
      (ns.drop (k + 1)) := frameW_drop hFT (k + 1)
  have hops : (outside i bs ow k).operators = (Frame.mk i bs ow).operators.drop (k + 1) := by
    simp [outside, Frame.operators, Frame.bound, List.map_drop]
  have hocc' : OccR w.ctx.prog A d ⟨Γ.definition, Γ.binders.drop (k + 1)⟩ (ns.drop (k + 1)) ops'
      (outside i bs ow k).operators (outside i bs ow k).owner l al := by
    rw [hops]
    exact OccR.operand g1 hb g3
  have hlt : k < bs.length := (List.getElem?_eq_some_iff.mp hk').1
  refine ⟨al.rank, al.layer, tiedW_of ?_ hd hocc' hFo, ?_⟩
  · exact (g1.operand_not_sizeOf H.setup hb).1
  · subst h1 h2
    simp only at hrk
    have hrows : rowsL w ⟨outside i bs ow k, l⟩ = rowsL w ⟨Frame.mk i bs ow, .binder k⟩ := rfl
    have hlen : (outside i bs ow k).bound.length < (Frame.mk i bs ow).bound.length := by
      simp [outside, Frame.bound]; omega
    rcases Nat.lt_or_ge al.rank a.rank with h | h
    · exact Or.inl h
    have hre : al.rank = a.rank := by omega
    rcases Nat.lt_or_ge al.layer a.layer with h' | h'
    · exact Or.inr (Or.inr (Or.inl ⟨hre, hrows, h'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hre, hrows, by omega, hlen⟩))

end Rank

end QueryDepthW

end Lemma.Ir
