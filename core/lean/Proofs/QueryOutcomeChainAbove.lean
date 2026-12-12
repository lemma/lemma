module

public import Proofs.QueryOutcomeChainFork
public import Proofs.QueryRankGood
public import Proofs.RankSpec
public import Proofs.QueryWorldTS

/-! Part OE of goal 5, run 14: **`AboveInside` (restricted to `Prov` frames) holds** in every world
of a plan (`TS.Hyp`), with no premise.

The operand case is `operand_lt`, once the operator is tied (`tied_of_level`: the occurrence of the
operator in the tied occurrence of the good place whose frame holds its level, `OccR.operatorAtW`,
with the scope of the frame outside the level, `frameW_drop`).

The body case replays the tied occurrence of `κ` from any tied occurrence `O*` of the operator
(`replay`): the way down from the operator to the expression of `κ` (parts, operands, bodies,
fallbacks) is the same, with the annotations and scopes that the ranking of `O*` gives (`OccR.ranked`,
`Ranked.exists_part`, `Ranked.body_inv`). The frame of `κ` is typed in the new scope level by level:
a binder at a position other than `0` is an element of an outcome of its list place (`Prov`), so it
has every element type of the list in a scope that types its frame (`TS.elemFrom_ok`); a binder at the
position `0` is the list operand itself (`GoodB.zero`), of its list type (`TS.operand_thunk`). Every
step down is below in the annotation (`Ann.Below`), so `κ` has a tied occurrence below every tied
occurrence of the operator, and `μ κ < μ ⟨X, op⟩` (`mu_lt`). -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepth

namespace OutcomeChain

open QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Lemmas on occurrences -/

/-- The fallback of a ranked `given` has evidence below it. -/
theorem Ranked.fallback_below {P : Program} {Γ : Scope} {ops : List (Nat × Nat)} {l : Nat}
    {fb : Option Expr} {a : Ann} {f : Expr} (h : Ranked P A Γ ops (.given l fb) a)
    (hf : f ∈ fb.toList) : ∃ pa, (f, pa) ∈ fb.toList.zip a.parts ∧ pa.Below a := by
  cases h with
  | plain hpl => exact absurd hpl (by simp [Expr.Plain])
  | body ho => simp [Expr.bodyOp?] at ho
  | keyed hx => simp at hx
  | given hT hl hfb hfr =>
    cases fb with
    | none => simp at hf
    | some f' =>
      simp only [Option.toList_some, List.mem_singleton] at hf
      subst hf
      match hp : a.parts, hl with
      | [pa], _ =>
        have hm : (f, pa) ∈ (some f).toList.zip a.parts := by simp [hp]
        exact ⟨pa, by simp, Or.inl (by simpa [hp] using hfb _ hm)⟩

/-- An occurrence inside an operator is no size. -/
theorem _root_.Lemma.Ir.OccR.not_sizeOf_of_ne {c : Ctx} {L : Limits} (hS : Setup c A L) {d : Nat} {Γ : Scope}
    {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR c.prog A d Γ ns ops oe ow e a) (hne : oe ≠ []) : ∀ m u, e ≠ .sizeOf m u := by
  cases h with
  | member => exact absurd rfl hne
  | size => exact absurd rfl hne
  | sizeOf => exact absurd rfl hne
  | part ho hp hn hg => exact ho.part_not_sizeOf hS (List.of_mem_zip hp).1 hn hg
  | operand ho hb => exact (ho.operand_not_sizeOf hS hb).1
  | body ho hb => exact (ho.operand_not_sizeOf hS hb).2
  | fallback ho hp =>
    have hf := (List.of_mem_zip hp).1
    exact ho.fallback_not_sizeOf hS (by
      revert hf
      cases ‹Option Expr› <;> simp [eq_comm])

/-- A list without the elements before a level and the level itself. -/
theorem drop_level {α : Type} (ys : List α) (x : α) (xs : List α) :
    (ys ++ x :: xs).drop (ys.length + 1) = xs := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [ih]

/-- **A level of the frame of a good place is tied**: the operator of the level, in the frame
outside it. -/
theorem tied_of_level {Y X : Frame} {e op : Expr} {ys : List ((Thunk × Nat) × Expr)}
    {β : Thunk × Nat} (hg : GoodP w A ⟨Y, e⟩) (hi : Y.instance = X.instance)
    (ho : Y.owner = X.owner) (hb : Y.bound = ys ++ (β, op) :: X.bound) :
    (∃ r l, TiedW w A ⟨X, op⟩ r l) ∧ ∃ l b, op.bodyOp? = some (l, b) := by
  obtain ⟨xi, xb, xo⟩ := X
  obtain ⟨⟨r, l, d, Γ, ns, ops, a, hd, hocc, hF, -⟩, -⟩ := hg.inv
  dsimp only at hd hocc hF
  change Y.instance = xi at hi
  change Y.owner = xo at ho
  change Y.bound = ys ++ (β, op) :: xb at hb
  have hops : Y.operators = ys.map (·.2) ++ op :: xb.map (·.2) := by
    simp [Frame.operators, hb]
  rw [hops] at hocc
  have hk : (ys.map (·.2) ++ op :: xb.map (·.2))[ys.length]? = some op := by simp
  obtain ⟨Γ', ns', ops', a_op, al, ab, l', b', h1, h2, -, -, h5, h6, h7⟩ :=
    OccR.operatorAtW ys.length hocc hk
  have hoe : (ys.map (·.2) ++ op :: xb.map (·.2)).drop (ys.length + 1) = xb.map (·.2) := by
    have := drop_level (ys.map (·.2)) op (xb.map (·.2))
    simpa using this
  rw [hoe, ho] at h1
  have hdrop := frameW_drop hF (ys.length + 1)
  have hX : Frame.mk Y.instance (Y.bound.drop (ys.length + 1)) Y.owner = Frame.mk xi xb xo := by
    rw [hb, hi, ho, drop_level]
  have hΓ : (⟨Γ.definition, Γ.binders.drop (ys.length + 1)⟩ : Scope) = Γ' := by
    obtain ⟨g1, g2⟩ := Γ'
    simp only at h5 h6
    rw [h5, h6]
  rw [hX, hΓ, ← h7] at hdrop
  have hd' : d = (⟨Frame.mk xi xb xo, op⟩ : Place).frame.instance.definition := by
    rw [hd, hi]; rfl
  exact ⟨⟨_, _, tiedW_of (Expr.not_sizeOf_of_bodyOp h2) hd' h1 hdrop⟩, l', b', h2⟩

/-- A list with an element at `n` is that element before the rest after it. -/
theorem drop_cons_of_getElem? {α : Type} {l : List α} {n : Nat} {x : α} (h : l[n]? = some x) :
    l.drop n = x :: l.drop (n + 1) := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons hn

/-! ## The replay of an occurrence from an occurrence of the operator -/

section Replay

variable (H : QueryDepthW.TS.Hyp w A L) {K : Frame} (hK : GoodF w A K)
  (hP : ProvE (QueryDepthW.TS.ElOK w A) w A K)

/-- The frame `K` without its `n` nearest binders. -/
def dropF (K : Frame) (n : Nat) : Frame := .mk K.instance (K.bound.drop n) K.owner

include H hK hP in
/-- **One body step of the replay**: the body of the operator of the binder `n` of `K`, from a tied
occurrence of the operator in the frame outside the binder, is tied in the frame with the binder, below
the operator. -/
theorem replay_body {n : Nat} {t : Thunk} {j : Nat} {e l b : Expr}
    (hn : K.bound[n]? = some ((t, j), e)) (hb : e.bodyOp? = some (l, b)) {d : Nat} {Γ : Scope}
    {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {a : Ann}
    (hocc : OccR w.ctx.prog A d Γ ns ops oe ow e a)
    (hF : FrameTyW w.ctx.prog A (dropF K (n + 1)) Γ ns) :
    ∃ (Γ' : Scope) (ns' : List Nat) (ops' : List (Nat × Nat)) (ab : Ann),
      OccR w.ctx.prog A d Γ' ns' ops' (e :: oe) ow b ab ∧
      FrameTyW w.ctx.prog A (dropF K n) Γ' ns' ∧ ab.Below a := by
  have hR := H.setup.planned.haccepted.hranked
  have hr := hocc.ranked hR
  have hl := hr.length_eq
  rw [Expr.parts_of_bodyOp hb] at hl
  obtain ⟨al, ab, hp⟩ : ∃ al ab, a.parts = [al, ab] := by
    match hp : a.parts, hl with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  obtain ⟨-, hbb, E, T₀, hT, hty, hrb⟩ := hr.body_inv hb hp
  refine ⟨_, _, _, ab, OccR.body hocc hb hp hT hty hrb, ?_, hbb⟩
  have hPe : QueryDepthW.PlaceTyW w.ctx.prog A ⟨dropF K (n + 1), e⟩ d Γ ns a := ⟨hocc.toOcc, hF⟩
  have hext : dropF K n = (dropF K (n + 1)).extend e t j := by
    show Frame.mk K.instance (K.bound.drop n) K.owner =
      Frame.mk K.instance (((t, j), e) :: K.bound.drop (n + 1)) K.owner
    rw [drop_cons_of_getElem? hn]
  have hout : outside K.instance K.bound K.owner n = dropF K (n + 1) := rfl
  rw [hext]
  by_cases hj : j = 0
  · subst hj
    obtain ⟨i, bs, ow'⟩ := K
    cases hK with
    | mk hi hbs =>
      have hB := hbs n t 0 e hn
      cases hB with
      | zero hbo _ =>
        rw [hb] at hbo
        simp only [Option.some.injEq, Prod.mk.injEq] at hbo
        obtain ⟨rfl, rfl⟩ := hbo
        exact QueryDepthW.TS.frameW_extend_zero 0 hF
          (QueryDepthW.TS.operand_thunk H hPe hb hT _ rfl) (QueryDepthW.TS.elem_wf H hPe hT)
      | pos _ hj' _ => exact absurd rfl hj'
  · obtain ⟨l', b', hbo, -, hel⟩ := hP n t j e hn hj
    rw [hb] at hbo
    simp only [Option.some.injEq, Prod.mk.injEq] at hbo
    obtain ⟨rfl, rfl⟩ := hbo
    rw [hout] at hel
    have hPl : QueryDepthW.PlaceTyW w.ctx.prog A ⟨dropF K (n + 1), l⟩ d Γ ns al :=
      ⟨(OccR.operand hocc hb hp).toOcc, hF⟩
    have ht : ThunkTyW w.ctx.prog A (dropF K (n + 1)) t (.elem E) 0 :=
      hel d Γ ns al hPl _ hT
    exact QueryDepthW.TS.frameW_extend_pos hF ht (QueryDepthW.TS.elem_wf H hPe hT) hj

include H hK hP in
/-- **The replay**: every occurrence of the expression of a place in `K` (inside the level of `op`,
with the binders `zs` inside it) has an occurrence from a tied occurrence of `op` in the frame outside
the level, whose scope types the frame, below the occurrence of `op`. -/
theorem replay {zs R : List ((Thunk × Nat) × Expr)} {β : Thunk × Nat} {op : Expr}
    (hbd : K.bound = zs ++ (β, op) :: R) {d : Nat} {Γs : Scope} {nss : List Nat}
    {opss : List (Nat × Nat)} {aS : Ann}
    (hs : OccR w.ctx.prog A d Γs nss opss (R.map (·.2)) K.owner op aS)
    (hsF : FrameTyW w.ctx.prog A (.mk K.instance R K.owner) Γs nss)
    {d' : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
    {ow : Option Nat} {e : Expr} {a : Ann} (h : OccR w.ctx.prog A d' Γ ns ops oe ow e a) :
    d' = d → ow = K.owner → ∀ n, n ≤ zs.length → oe = (K.bound.drop n).map (·.2) →
      ∃ (Γ' : Scope) (ns' : List Nat) (ops' : List (Nat × Nat)) (a' : Ann),
        OccR w.ctx.prog A d Γ' ns' ops' oe K.owner e a' ∧
        FrameTyW w.ctx.prog A (dropF K n) Γ' ns' ∧ a'.Below aS := by
  have hR := H.setup.planned.haccepted.hranked
  have hlen : ∀ n, n ≤ zs.length → K.bound.drop n ≠ [] := by
    intro n hn hnil
    have := congrArg List.length hnil
    simp [hbd] at this
    omega
  induction h with
  | member =>
    intro _ _ n hn hoe
    exact absurd (List.map_eq_nil_iff.mp hoe.symm) (hlen n hn)
  | size =>
    intro _ _ n hn hoe
    exact absurd (List.map_eq_nil_iff.mp hoe.symm) (hlen n hn)
  | sizeOf =>
    intro _ _ n hn hoe
    exact absurd (List.map_eq_nil_iff.mp hoe.symm) (hlen n hn)
  | part ho hp hn' hg ih =>
    intro hd how n hn hoe
    obtain ⟨Γ', ns', ops', a', h1, h2, h3⟩ := ih hd how n hn hoe
    obtain ⟨pa, hpa, hbl⟩ := (h1.ranked hR).exists_part (List.of_mem_zip hp).1
    exact ⟨Γ', ns', ops', pa, OccR.part h1 hpa hn' hg, h2, hbl.trans h3⟩
  | operand ho hb hp ih =>
    intro hd how n hn hoe
    obtain ⟨Γ', ns', ops', a', h1, h2, h3⟩ := ih hd how n hn hoe
    have hr := h1.ranked hR
    have hl := hr.length_eq
    rw [Expr.parts_of_bodyOp hb] at hl
    obtain ⟨al, ab, hp'⟩ : ∃ al ab, a'.parts = [al, ab] := by
      match hq : a'.parts, hl with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    exact ⟨Γ', ns', ops', al, OccR.operand h1 hb hp', h2, (hr.body_inv hb hp').1.trans h3⟩
  | fallback ho hp ih =>
    intro hd how n hn hoe
    obtain ⟨Γ', ns', ops', a', h1, h2, h3⟩ := ih hd how n hn hoe
    obtain ⟨pa, hpa, hbl⟩ := Ranked.fallback_below (h1.ranked hR) (List.of_mem_zip hp).1
    exact ⟨Γ', ns', ops', pa, OccR.fallback h1 hpa, h2, hbl.trans h3⟩
  | @body Γ0 ns0 ops0 oe' ow0 e' l b a0 al ab E ho hb hp hT T₀ hty hrb ih =>
    intro hd how n hn hoe
    subst hd how
    obtain ⟨x, hx⟩ : ∃ x, K.bound[n]? = some x := by
      have : n < K.bound.length := by rw [hbd]; simp; omega
      exact ⟨_, List.getElem?_eq_getElem this⟩
    have hdn : K.bound.drop n = x :: K.bound.drop (n + 1) := drop_cons_of_getElem? hx
    rw [hdn, List.map_cons, List.cons.injEq] at hoe
    obtain ⟨hex, hoe'⟩ := hoe
    obtain ⟨⟨t, j⟩, xo⟩ := x
    simp only at hex
    subst hex
    rcases Nat.lt_or_ge n zs.length with hlt | hge
    · obtain ⟨Γ', ns', ops', a', h1, h2, h3⟩ := ih rfl rfl (n + 1) hlt hoe'
      obtain ⟨Γ'', ns'', ops'', ab, g1, g2, g3⟩ := replay_body H hK hP hx hb h1 h2
      exact ⟨Γ'', ns'', ops'', ab, g1, g2, g3.trans h3⟩
    · have hnz : n = zs.length := by omega
      subst hnz
      have hxo : K.bound[zs.length]? = some (β, op) := by rw [hbd]; simp
      rw [hx] at hxo
      simp only [Option.some.injEq, Prod.mk.injEq] at hxo
      obtain ⟨hβ, rfl⟩ := hxo
      have hR' : K.bound.drop (zs.length + 1) = R := by rw [hbd]; simp
      rw [hR'] at hoe'
      subst hoe'
      have hsF' : FrameTyW w.ctx.prog A (dropF K (zs.length + 1)) Γs nss := by
        simp only [dropF, hR']
        exact hsF
      exact replay_body H hK hP hx hb hs hsF'

end Replay

/-! ## `AboveInside` -/

/-- **`AboveInsideE` holds in every world of a plan** for binders whose elements have the element
types of their list (`ElOK`): a good place whose frame has its binders from `E`, inside the body of an
operator or its list operand, is below the operator (run 18: `aboveInside_of_hyp` for any `E`). -/
theorem aboveInsideE_of_hyp (H : QueryDepthW.TS.Hyp w A L) {E : Place → Thunk → Prop}
    (hE : ∀ κ t, E κ t → QueryDepthW.TS.ElOK w A κ t) : AboveInsideE E w A := by
  intro κ X op hg hPκ' hin hH hlt
  have hPκ : ProvE (QueryDepthW.TS.ElOK w A) w A κ.frame := fun k t j op' hk hj => by
    obtain ⟨l, b, hb, hgl, he⟩ := hPκ' k t j op' hk hj
    exact ⟨l, b, hb, hgl, hE _ _ he⟩
  obtain ⟨Y, eY, ys, β, hgY, hYi, hYo, hYb⟩ := hH
  obtain ⟨hne, l0, b0, hb0⟩ := tied_of_level hgY hYi hYo hYb
  have hnl : ¬ LeafW w ⟨X, op⟩ :=
    not_leaf (fun f n args h => by simp only at h; rw [h] at hb0; simp [Expr.bodyOp?] at hb0)
      (fun h => by
        cases op <;> simp_all [Expr.IsGiven, Expr.bodyOp?])
  suffices hk : μ w A κ < μ w A ⟨X, op⟩ from lt_asymm hlt hk
  rcases hin with ⟨hi, ho, zs, β', hbd⟩ | ⟨hX, b, hbo⟩
  · obtain ⟨⟨r, l, d, Γ, ns, ops, a, hd, hocc, hF, -⟩, hK⟩ := hg.inv
    have hκne : κ.frame.operators ≠ [] := by simp [Frame.operators, hbd]
    have hse := hocc.not_sizeOf_of_ne H.setup hκne
    refine mu_lt hne hnl fun r' l' ht => ?_
    obtain ⟨ds, Γs, nss, opss, aS, hds, hs, hsF, hr', hl'⟩ :=
      tiedW_inv (Expr.not_sizeOf_of_bodyOp hb0) ht
    have hds' : ds = d := by rw [hds, hd]; exact congrArg Instance.definition hi.symm
    subst hds'
    have hXK : X = Frame.mk κ.frame.instance (X.bound) κ.frame.owner := by
      obtain ⟨xi, xb, xo⟩ := X
      change κ.frame.instance = xi at hi
      change κ.frame.owner = xo at ho
      rw [hi, ho]
      rfl
    have hs' : OccR w.ctx.prog A ds Γs nss opss (X.bound.map (·.2)) κ.frame.owner op aS := by
      rw [ho]; exact hs
    rw [hXK] at hsF
    obtain ⟨Γ', ns', ops', a', h1, h2, h3⟩ :=
      replay H hK hPκ hbd hs' hsF hocc rfl rfl 0 (Nat.zero_le _) (by simp [Frame.operators])
    have h2' : FrameTyW w.ctx.prog A κ.frame Γ' ns' := by
      have : dropF κ.frame 0 = κ.frame := by
        cases κ.frame; simp [dropF, Frame.instance, Frame.bound, Frame.owner]
      rw [this] at h2
      exact h2
    have htκ : TiedW w A κ a'.rank a'.layer := tiedW_of hse hd h1 h2'
    refine ⟨_, _, htκ, ?_⟩
    have hrows : rowsL w κ = rowsL w ⟨X, op⟩ := by simp [rowsL, hi]
    rcases h3 with h3 | ⟨h3, h4⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, hrows, by omega⟩))
  · obtain ⟨κf, κe⟩ := κ
    simp only at hX hbo
    subst hX
    exact (operand_lt H hbo hne hnl).2

/-- **`AboveInside` holds in every world of a plan**: a good place whose frame has its binders from
the world, inside the body of an operator or its list operand, is below the operator. -/
theorem aboveInside_of_hyp (H : QueryDepthW.TS.Hyp w A L) : AboveInside w A :=
  aboveInsideE_of_hyp H fun _ _ h => QueryDepthW.TS.elemFrom_ok H h

end OutcomeChain

namespace OutcomeReach

open OutcomeChain

variable {w : World} {A : Annotations}

/-- **Part 2 of `ChainSlots` from the binders of the chain frames** and `ElemsBelow` at good places
(`AboveInside` holds: `aboveInside_of_hyp`, in the world of the reached place). -/
theorem chainNoFork_of_prov (hP : ChainProv w A) (h2 : ∀ κ, GoodP w A κ → ElemsBelow w A κ) :
    ChainNoFork w A := by
  intro π M rs o hπ hel hch hs hv
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  exact chainNoFork_of hP h2 (aboveInside_of_hyp H) π M rs o hπ hel hch hs hv

/-- **`ChainSlots` from the premises left** (run 14): the binders of the reached frames and of the
frames in elements come from the world (`ReachedProv`, `ElemProv`), the elements of good places nest
only frames whose levels are below them (`ElemsBelow`), and Claim B (`ChainFrames`). -/
theorem chainSlots_of_parts (hR : ReachedProv w A) (hE : ElemProv w A)
    (h2 : ∀ κ, GoodP w A κ → ElemsBelow w A κ) (hB : ChainFrames w A) : ChainSlots w A :=
  chainSlots_of (chainNoFork_of_prov (chainProv_of hR hE) h2) hB

/-- **`WorldDepth` from the premises left** (run 14). -/
theorem worldDepth_of_parts (hR : ReachedProv w A) (hE : ElemProv w A)
    (h2 : ∀ κ, GoodP w A κ → ElemsBelow w A κ) (hB : ChainFrames w A) : WorldDepth w A :=
  worldDepth_of_chainSlots (chainSlots_of_parts hR hE h2 hB)

end OutcomeReach

end Lemma.Ir
