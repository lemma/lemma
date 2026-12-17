module
public import Proofs.RankSpec
public import Proofs.RankInvSpec
public import Proofs.ProgressKeyed

/-! The facts about the order `Ctx.Lower` that progress needs (`ReadsLowerSpec`), from the rank
invariant (`FramedR`, `MemoR`): the places of the fields that read a place of the same frame, and
the instance frame. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem PlaceRk.mono' {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {π : Place} (h : PlaceRk c A S π) : PlaceRk c A S' π := ⟨h.1, h.2.1, hS _ h.2.2⟩

theorem ValRk.mono' {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {κ : Place} {v : Value} (h : ValRk c A S κ v) : ValRk c A S' κ v := by
  refine ValRk.rec (motive_1 := fun v _ => ValRk c A S' κ v)
    (motive_2 := fun t _ => ThunkRk c A S' κ t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact .bool
  · exact .num
  · exact .amt
  · exact .radical
  · exact .text
  · exact fun _ _ ih1 ih2 => .range ih1 ih2
  · exact fun _ ih => .list ih
  · exact fun h hr => .inst (hS _ h) hr
  · exact fun h1 h2 _ ih => .keyed (fun r hr => hS _ (h1 r hr)) h2 ih
  · exact fun _ ih => .ready ih
  · exact fun h hl => .pending (h.mono' hS) hl

theorem ThunkRk.mono' {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {κ : Place} {t : Thunk} (h : ThunkRk c A S κ t) : ThunkRk c A S' κ t := by
  cases h with
  | ready h => exact .ready (h.mono' hS)
  | pending h hl => exact .pending (h.mono' hS) hl

/-- A value below a place is below every place above it. -/
theorem ValRk.up' {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ κ' : Place}
    (hk : c.Lower A κ κ') {v : Value} (h : ValRk c A S κ v) : ValRk c A S κ' v := by
  refine ValRk.rec (motive_1 := fun v _ => ValRk c A S κ' v)
    (motive_2 := fun t _ => ThunkRk c A S κ' t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact .bool
  · exact .num
  · exact .amt
  · exact .radical
  · exact .text
  · exact fun _ _ ih1 ih2 => .range ih1 ih2
  · exact fun _ ih => .list ih
  · exact fun h hr => .inst h hr
  · exact fun h1 h2 _ ih => .keyed h1 h2 ih
  · exact fun _ ih => .ready ih
  · exact fun h hl => .pending h (c.lower_trans A hl hk)

theorem FrameClosed.mono' {c : Ctx} {A : Annotations} {S S' : Frame → Prop}
    (hS : ∀ Ψ, S Ψ → S' Ψ) {Ψ : Frame} (h : FrameClosed c A S Ψ) : FrameClosed c A S' Ψ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun k e' Φ' hk => ?_, fun l e' Φ' hk => ?_, fun k v hk op l b ho hb => ?_,
    fun l fb v hk => ?_, h5, h6, h7, h8⟩
  · obtain ⟨a, b⟩ := h1 k e' Φ' hk; exact ⟨a.mono' hS, b⟩
  · obtain ⟨a, b⟩ := h2 l e' Φ' hk; exact ⟨a.mono' hS, b⟩
  · exact (h3 k v hk op l b ho hb).mono' hS
  · exact (h4 l fb v hk).mono' hS

/-- The rank part of `FramedR`: a place with a tied occurrence, in a good frame. -/
def RkP (c : Ctx) (A : Annotations) (π : Place) : Prop :=
  TiedP c A π ∧ TiedTy c A π ∧ FrameRk c A π.frame

/-- The invariant that progress takes: the place is framed and ranked, and so is the memo. -/
def RInv (c : Ctx) (A : Annotations) (M : Memo) (π : Place) : Prop :=
  FramedR c A π ∧ MemoR c A M

theorem FramedR.rk {c : Ctx} {A : Annotations} {π : Place} (h : FramedR c A π) : RkP c A π :=
  h.2

theorem RkP.framed {c : Ctx} {A : Annotations} {π : Place} (hg : FramedG c A π) (h : RkP c A π) :
    FramedR c A π := ⟨hg, h⟩

/-- A place in the frame of a ranked place has the typing and the good frame of it. -/
theorem RkP.of_frame {c : Ctx} {A : Annotations} {π π' : Place} (h : RkP c A π)
    (hf : π'.frame = π.frame) (ht : TiedP c A π') : RkP c A π' := by
  rcases π with ⟨Φ, e⟩
  rcases π' with ⟨Φ', e'⟩
  simp only at hf
  subst hf
  exact ⟨ht, h.2.1, h.2.2⟩

/-- A place that has a part, and reads it, is not a place that reads nothing. -/
theorem Place.not_term_of_part {c : Ctx} {Φ : Frame} {e p : Expr} (hp : p ∈ e.parts)
    (hg : ¬ e.IsGiven) (hna : ∀ f n args, e ≠ .apply f n args) :
    ¬ (⟨Φ, e⟩ : Place).Term c := by
  cases e <;> simp_all [Place.Term, Expr.parts, Expr.IsGiven]

/-- The part of a tied place is tied. -/
theorem Ctx.tiedP_part {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {e p : Expr} (hp : p ∈ e.parts) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hne : TiedP c A ⟨Φ, e⟩) : TiedP c A ⟨Φ, p⟩ := by
  obtain ⟨r, l, d, Γ, ns, ops, a, hd, hocc, -⟩ := hne
  obtain ⟨pa, ht, -⟩ := Ctx.tied_part hS.planned.haccepted.hranked hd hocc hp hn hg
    (hocc.part_not_sizeOf hS hp hn hg)
  exact ⟨_, _, ht⟩

/-- The list operand of a tied place is tied. -/
theorem Ctx.tiedP_operand {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {e l b : Expr} (hb : e.bodyOp? = some (l, b)) (hne : TiedP c A ⟨Φ, e⟩) :
    TiedP c A ⟨Φ, l⟩ := by
  obtain ⟨r, l', d, Γ, ns, ops, a, hd, hocc, -⟩ := hne
  obtain ⟨pa, ht, -⟩ := Ctx.tied_operand hS.planned.haccepted.hranked hd hocc hb
    (hocc.operand_not_sizeOf hS hb).1
  exact ⟨_, _, ht⟩

/-- The fallback of a tied `given` is tied. -/
theorem Ctx.tiedP_fallback {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {l : Nat} {f : Expr} (hne : TiedP c A ⟨Φ, .given l (some f)⟩) : TiedP c A ⟨Φ, f⟩ := by
  obtain ⟨r, l', d, Γ, ns, ops, a, hd, hocc, -⟩ := hne
  obtain ⟨hl, hfb⟩ := (hocc.ranked hS.planned.haccepted.hranked).given_inv
  obtain ⟨pa, hpa⟩ : ∃ pa, a.parts = [pa] := by
    match hp : a.parts, hl with
    | [x], _ => exact ⟨x, rfl⟩
  have hmem : (f, pa) ∈ (some f).toList.zip a.parts := by simp [hpa]
  exact ⟨_, _, Ctx.tied_of_occ (c := c) (A := A) (π := ⟨Φ, f⟩)
    (hocc.fallback_not_sizeOf hS rfl) hd (OccR.fallback hocc hmem)⟩

/-- A frame of no binders in the instance of a good frame is good. -/
theorem FrameRk.move {c : Ctx} {A : Annotations} {Φ Ψ : Frame} (h : FrameRk c A Φ)
    (hi : Ψ.instance = Φ.instance) (hb : Ψ.bound = []) : FrameRk c A Ψ := by
  obtain ⟨S, hS, hcl⟩ := h
  let S' : Frame → Prop := fun Ξ => S Ξ ∨ ∃ Ξ0, S Ξ0 ∧ Ξ.instance = Ξ0.instance ∧ Ξ.bound = []
  have hsub : ∀ Ξ, S Ξ → S' Ξ := fun Ξ h => Or.inl h
  refine ⟨S', Or.inr ⟨Φ, hS, hi, hb⟩, fun Ξ hΞ => ?_⟩
  rcases hΞ with hΞ | ⟨Ξ0, h0, hi0, hb0⟩
  · exact (hcl Ξ hΞ).mono' hsub
  · obtain ⟨-, h2, -, h4, h5, h6, h7, -⟩ := hcl Ξ0 h0
    have hbin : ∀ k : Nat, Ξ.binders[k]? = none := by
      intro k; simp [Frame.binders, hb0]
    have hbs : Ξ.binders = [] := by simp [Frame.binders, hb0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k e' Φ' hk
      rw [hbin] at hk; cases hk
    · intro l e' Φ' hk
      rw [hi0] at hk
      obtain ⟨a, b⟩ := h2 l e' Φ' hk
      rw [hi0]
      exact ⟨a.mono' hsub, b⟩
    · intro k v hk
      rw [hbin] at hk; cases hk
    · intro l fb v hk
      rw [hi0] at hk ⊢
      exact (h4 l fb v hk).mono' hsub
    · rw [hi0]; exact h5
    · rw [hi0]; exact h6
    · rw [hi0]; exact h7
    · intro x d Γ ns ops a hd hocc
      have hoe : Ξ.operators = [] := by simp [Frame.operators, hb0]
      rw [hoe] at hocc
      obtain ⟨hΓ, hns⟩ := hocc.root_scope rfl
      have hdef := hocc.definition
      refine FrameTy.mk (by simp [hΓ]) (by rw [hi0]; exact h6) ?_ ?_ ?_ ?_
      · rw [hdef]; exact hd.symm
      · simp [hbs, hΓ]
      · simp [hns, hΓ]
      · intro p hp; simp [hbs] at hp

theorem FrameRk.tiedTy {c : Ctx} {A : Annotations} {Φ : Frame} (h : FrameRk c A Φ) (x : Expr) :
    TiedTy c A ⟨Φ, x⟩ := by
  obtain ⟨S, hS, hcl⟩ := h
  exact (hcl Φ hS).2.2.2.2.2.2.2

theorem RkP.of_good {c : Ctx} {A : Annotations} {π : Place} (ht : TiedP c A π)
    (hf : FrameRk c A π.frame) : RkP c A π := ⟨ht, hf.tiedTy π.expr, hf⟩

theorem PlaceRk.rk {c : Ctx} {A : Annotations} {S : Frame → Prop} {π : Place}
    (h : PlaceRk c A S π) (hcl : ∀ Ψ, S Ψ → FrameClosed c A S Ψ) : RkP c A π :=
  ⟨h.1, h.2.1, ⟨S, h.2.2, hcl⟩⟩

/-- The expression of a member is tied in the frame of its instance. -/
theorem Ctx.tiedP_member {c : Ctx} {A : Annotations} {j : Instance} {D : Definition}
    {m : MemberDecl} {l : Nat} (hD : c.prog.definitions[j.definition]? = some D)
    (hm : D.member l = some m) (hs : ∀ m' u, m.expr ≠ .sizeOf m' u) :
    TiedP c A ⟨j.frame l, m.expr⟩ := by
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  have hocc' : OccR c.prog A j.definition ⟨j.definition, []⟩ [] []
      (j.frame l).operators (j.frame l).owner m.expr (A.member j.definition m.label) := by
    simp only [Instance.frame, Frame.operators, Frame.bound, Frame.owner, List.map_nil]
    rw [← hlab]
    exact OccR.member hD hmem
  exact ⟨_, _, Ctx.tied_of_occ (c := c) (A := A) (π := ⟨j.frame l, m.expr⟩) hs rfl hocc'⟩

/-- The expression of the size of a unit is tied in the size frame. -/
theorem Ctx.tiedP_size {c : Ctx} {A : Annotations} {j : Instance} {m u : Nat} {D : Definition}
    {e : Expr} (hD : c.prog.definitions[j.definition]? = some D) (he : D.size m u = some e)
    (hs : ∀ m' u', e ≠ .sizeOf m' u') : TiedP c A ⟨j.sizeFrame, e⟩ := by
  obtain ⟨t, htb, row, hr, h1, h2, h3⟩ := Definition.size_mem he
  subst h3
  exact ⟨_, _, Ctx.tied_of_occ (c := c) (A := A) (π := ⟨j.sizeFrame, row.size⟩) hs rfl
    (OccR.size hD htb hr)⟩

theorem Place.not_term_of_bodyOp {c : Ctx} {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b)) :
    ¬ (⟨Φ, e⟩ : Place).Term c := by
  cases e <;> simp_all [Place.Term, Expr.bodyOp?]

theorem rf_part {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (e p : Expr) (M : Memo) (hI : RInv c A M ⟨Φ, e⟩) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hna : ∀ f n args, e ≠ .apply f n args) (hp : p ∈ e.parts) :
    c.Lower A ⟨Φ, p⟩ ⟨Φ, e⟩ ∧ RkP c A ⟨Φ, p⟩ :=
  ⟨Ctx.lower_part' hS hp hn hg hI.1.rk.1 (Place.not_term_of_part hp hg hna),
    RkP.of_good (Ctx.tiedP_part hS hp hn hg hI.1.rk.1) hI.1.rk.2.2⟩

theorem rf_operand {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (e l b : Expr) (M : Memo) (hI : RInv c A M ⟨Φ, e⟩) (hb : e.bodyOp? = some (l, b)) :
    c.Lower A ⟨Φ, l⟩ ⟨Φ, e⟩ ∧ RkP c A ⟨Φ, l⟩ :=
  ⟨Ctx.lower_operand' hS hb hI.1.rk.1 (Place.not_term_of_bodyOp hb),
    RkP.of_good (Ctx.tiedP_operand hS hb hI.1.rk.1) hI.1.rk.2.2⟩

theorem rf_fallback {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (l : Nat) (f : Expr) (M : Memo) (hI : RInv c A M ⟨Φ, .given l (some f)⟩)
    (hreq : c.req (Φ.instance.path ++ [.label l]) = none) :
    c.Lower A ⟨Φ, f⟩ ⟨Φ, .given l (some f)⟩ ∧ RkP c A ⟨Φ, f⟩ :=
  ⟨Ctx.lower_fallback hS hreq hI.1.rk.1,
    RkP.of_good (Ctx.tiedP_fallback hS hI.1.rk.1) hI.1.rk.2.2⟩

theorem rf_name {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (l : Nat) (D : Definition) (m : MemberDecl) (M : Memo) (hI : RInv c A M ⟨Φ, .name l⟩)
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m) :
    c.Lower A ⟨Φ.instance.frame l, m.expr⟩ ⟨Φ, .name l⟩ ∧
      RkP c A ⟨Φ.instance.frame l, m.expr⟩ :=
  ⟨Ctx.lower_name' hS hD hm hI.1.rk.1,
    RkP.of_good (Ctx.tiedP_member hD hm (hS.member_not_sizeOf hD hm))
      (hI.1.rk.2.2.move rfl rfl)⟩

theorem rf_sizeRow {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (j : Instance)
    (m u : Nat) (D : Definition) (e : Expr) (M : Memo) (hI : RInv c A M ⟨j.sizeFrame, .sizeOf m u⟩)
    (hD : c.prog.definitions[j.definition]? = some D) (he : D.size m u = some e) :
    c.Lower A ⟨j.sizeFrame, e⟩ ⟨j.sizeFrame, .sizeOf m u⟩ ∧ RkP c A ⟨j.sizeFrame, e⟩ :=
  ⟨Ctx.lower_sizeOf' hS hD he hI.1.rk.1,
    RkP.of_good (Ctx.tiedP_size hD he (hS.size_not_sizeOf hD he)) hI.1.rk.2.2⟩

theorem rf_binder {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (k : Nat) (e' : Expr) (Φ' : Frame) (M : Memo) (hI : RInv c A M ⟨Φ, .binder k⟩)
    (hk : Φ.binders[k]? = some (.pending e' Φ')) :
    c.Lower A ⟨Φ', e'⟩ ⟨Φ, .binder k⟩ ∧ RkP c A ⟨Φ', e'⟩ := by
  obtain ⟨S, hSΦ, hcl⟩ := hI.1.rk.2.2
  obtain ⟨hpl, hlow⟩ := (hcl Φ hSΦ).1 k e' Φ' hk
  exact ⟨Ctx.lower_binder' hS hk hI.1.rk.1 hlow, hpl.rk hcl⟩

theorem rf_argument {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (l : Nat) (fb : Option Expr) (e' : Expr) (Φ' : Frame) (M : Memo)
    (hI : RInv c A M ⟨Φ, .given l fb⟩) (harg : Φ.instance.argument l = some (.pending e' Φ')) :
    c.Lower A ⟨Φ', e'⟩ ⟨Φ, .given l fb⟩ ∧ RkP c A ⟨Φ', e'⟩ := by
  obtain ⟨S, hSΦ, hcl⟩ := hI.1.rk.2.2
  obtain ⟨hpl, hth⟩ := (hcl Φ hSΦ).2.1 l e' Φ' harg
  exact ⟨Ctx.lower_argument hS (by rw [harg]) hI.1.rk.1 (by
    obtain ⟨r', l'', ht, hlt⟩ := hth; exact ⟨r', l'', ht, hlt⟩), hpl.rk hcl⟩

/-- A good frame extended by an element of the list that the operand of the operator is, whose thunk
is ranked below the operand and has the type of an element in every scope the operand is typed in,
is good. -/
theorem FrameRk.extend {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    (hΦ : FrameRk c A Φ) {e l b : Expr} (hb : e.bodyOp? = some (l, b)) {t : Thunk} {j : Nat}
    {S1 : Frame → Prop} (hS1 : ∀ Ψ, S1 Ψ → FrameClosed c A S1 Ψ)
    (ht : ThunkRk c A S1 ⟨Φ, l⟩ t)
    (hT : ∀ (d : Nat) (Γ' : Scope) (ns' : List Nat) (E : Elem) (al : Ann),
      FrameTy c.prog A Φ Γ' ns' → Occ c.prog A d Γ' ns' l al → Typed c.prog Γ' l (.list E) →
      ThunkTy c.prog A Φ t (.elem E) 0) :
    FrameRk c A (Φ.extend e t j) := by
  obtain ⟨S0, h0, hcl0⟩ := hΦ
  let S' : Frame → Prop := fun Ξ => S0 Ξ ∨ S1 Ξ ∨ Ξ = Φ.extend e t j
  have hsub0 : ∀ Ξ, S0 Ξ → S' Ξ := fun Ξ h => Or.inl h
  have hsub1 : ∀ Ξ, S1 Ξ → S' Ξ := fun Ξ h => Or.inr (Or.inl h)
  refine ⟨S', Or.inr (Or.inr rfl), fun Ξ hΞ => ?_⟩
  rcases hΞ with hΞ | hΞ | rfl
  · exact (hcl0 Ξ hΞ).mono' hsub0
  · exact (hS1 Ξ hΞ).mono' hsub1
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcl0 Φ h0
    rcases Φ with ⟨i, bs, ow⟩
    refine ⟨?_, ?_, ?_, ?_, c5, c6, c7, ?_⟩
    · intro k e' Φ' hk
      cases k with
      | zero =>
        simp only [Frame.extend, Frame.binders, Frame.bound, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq] at hk
        subst hk
        cases ht with
        | pending hpl hlo =>
          refine ⟨hpl.mono' hsub1, ?_⟩
          intro op l' b' hop hbo
          simp only [Frame.extend, Frame.operators, Frame.bound, List.map_cons,
            List.getElem?_cons_zero, Option.some.injEq] at hop
          subst hop
          rw [hb] at hbo
          simp only [Option.some.injEq, Prod.mk.injEq] at hbo
          obtain ⟨rfl, -⟩ := hbo
          simpa [Frame.outside, Frame.extend, Frame.instance, Frame.bound, Frame.owner, List.drop_succ_cons] using hlo
      | succ k =>
        simp only [Frame.extend, Frame.binders, Frame.bound, List.map_cons,
          List.getElem?_cons_succ] at hk
        obtain ⟨a, b'⟩ := c1 k e' Φ' hk
        refine ⟨a.mono' hsub0, ?_⟩
        intro op l' b'' hop hbo
        simp only [Frame.extend, Frame.operators, Frame.bound, List.map_cons,
          List.getElem?_cons_succ] at hop
        have := b' op l' b'' hop hbo
        simpa [Frame.outside, Frame.extend, Frame.instance, Frame.bound, Frame.owner, List.drop_succ_cons] using this
    · intro l' e' Φ' hk
      obtain ⟨a, b'⟩ := c2 l' e' Φ' hk
      exact ⟨a.mono' hsub0, b'⟩
    · intro k v hk op l' b' hop hbo
      cases k with
      | zero =>
        simp only [Frame.extend, Frame.binders, Frame.bound, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq] at hk
        subst hk
        cases ht with
        | ready hv =>
          simp only [Frame.extend, Frame.operators, Frame.bound, List.map_cons,
            List.getElem?_cons_zero, Option.some.injEq] at hop
          subst hop
          rw [hb] at hbo
          simp only [Option.some.injEq, Prod.mk.injEq] at hbo
          obtain ⟨rfl, -⟩ := hbo
          simpa [Frame.outside, Frame.extend, Frame.instance, Frame.bound, Frame.owner, List.drop_succ_cons] using hv.mono' hsub1
      | succ k =>
        simp only [Frame.extend, Frame.binders, Frame.bound, List.map_cons,
          List.getElem?_cons_succ] at hk
        simp only [Frame.extend, Frame.operators, Frame.bound, List.map_cons,
          List.getElem?_cons_succ] at hop
        have := c3 k v hk op l' b' hop hbo
        simpa [Frame.outside, Frame.extend, Frame.instance, Frame.bound, Frame.owner, List.drop_succ_cons] using this.mono' hsub0
    · intro l' fb v hk
      exact (c4 l' fb v hk).mono' hsub0
    · intro x d Γ ns ops a hd hocc
      obtain ⟨Γ', ns', ops', a_op, al, ab, l₀, b₀, E, hpar, hbo, hp, -, hΓ, hns, hlT⟩ :=
        hocc.nearest' (op := e) (oe' := (Frame.mk i bs ow).operators) rfl
      rw [hb] at hbo
      simp only [Option.some.injEq, Prod.mk.injEq] at hbo
      obtain ⟨rfl, rfl⟩ := hbo
      have hF : FrameTy c.prog A (Frame.mk i bs ow) Γ' ns' := c8 e d Γ' ns' ops' a_op hd hpar
      have hocc_l := (OccR.operand hpar hb hp).toOcc
      have hth := hT d Γ' ns' E al hF hocc_l hlT
      have hbw : ∀ T' ∈ Γ'.binders, T'.WF c.prog Γ'.definition := by
        cases hF with
        | mk hw' _ _ _ _ _ => exact hw'
      have hwE : Ty.WF c.prog Γ'.definition (.elem E) := infra.typedWF c A L Γ' l (.list E) hS hbw hlT
      subst hΓ hns
      exact infra.frameExtend c.prog A _ Γ' ns' e t (.elem E) 0 j hF hth hwE

/-- The body of a tied list operator, in the frame of an element, is tied. -/
theorem Ctx.tiedP_body {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {e l b : Expr} (hb : e.bodyOp? = some (l, b)) (t : Thunk) (j : Nat)
    (hne : TiedP c A ⟨Φ, e⟩) : TiedP c A ⟨Φ.extend e t j, b⟩ := by
  obtain ⟨r, l', d, Γ, ns, ops, a, hd, hocc, -⟩ := hne
  obtain ⟨ab, ht, -⟩ := Ctx.tied_body hS.planned.haccepted.hranked hd hocc hb
    (hocc.operand_not_sizeOf hS hb).2 t j
  exact ⟨_, _, ht⟩

/-- A thunk of the list that a value is, is ranked below the place that holds it. -/
theorem ValRk.thunk {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ : Place} {v : Value}
    (h : ValRk c A S κ v) {ts : List Thunk} (hts : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) :
    ThunkRk c A S κ t := by
  cases h with
  | list h' =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts; exact h' t ht
  | keyed h1 h2 _ =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact .ready (.inst (h1 r hr) (h2 r hr))
  | _ => simp [Value.asList?] at hts

/-- The place of the body of an operator at an element of the list that its operand has in the memo. -/
theorem rf_body {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (e l b : Expr) (M : Memo) (hI : RInv c A M ⟨Φ, e⟩) (hb : e.bodyOp? = some (l, b)) (v : Value)
    (ts : List Thunk) (t : Thunk) (j : Nat) (hm : M ⟨Φ, l⟩ = some (.val v))
    (hva : v.asList? = some ts) (hj : ts[j]? = some t) :
    c.Lower A ⟨Φ.extend e t (j + 1), b⟩ ⟨Φ, e⟩ ∧ RkP c A ⟨Φ.extend e t (j + 1), b⟩ := by
  have hmem : t ∈ ts := List.mem_of_getElem? hj
  obtain ⟨hfr, hok, hrv⟩ := hI.2 _ _ hm
  obtain ⟨S1, hcl1, hv1⟩ := hrv v rfl
  have hth := hv1.thunk hva hmem
  have hext := FrameRk.extend hS hI.1.rk.2.2 hb hcl1 hth (j := j + 1) (by
    intro d Γ' ns' E al hF hocc hty
    have h1 := hok.1 d Γ' al ns' (.list E) hF hocc hty
    obtain ⟨ts', hts', -, hth'⟩ := ValTy.asList h1
    rw [hva] at hts'
    cases hts'
    exact hth' t hmem)
  exact ⟨Ctx.lower_body' hS hb t (j + 1) hI.1.rk.1 (Place.not_term_of_bodyOp hb),
    RkP.of_good (Ctx.tiedP_body hS hb t (j + 1) hI.1.rk.1) hext⟩

/-- The place of an element of the list that `first`, `last`, `unique`, `index` or `find` reads. -/
theorem rf_element {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (e l : Expr) (M : Memo) (hI : RInv c A M ⟨Φ, e⟩)
    (he : e = .first l ∨ e = .last l ∨ e = .unique l ∨ e = .index l ∨ ∃ cond, e = .find l cond)
    (v : Value) (ts : List Thunk) (e' : Expr) (Φ' : Frame) (hm : M ⟨Φ, l⟩ = some (.val v))
    (hva : v.asList? = some ts) (hmem : .pending e' Φ' ∈ ts) :
    c.Lower A ⟨Φ', e'⟩ ⟨Φ, e⟩ ∧ RkP c A ⟨Φ', e'⟩ := by
  obtain ⟨-, -, hrv⟩ := hI.2 _ _ hm
  obtain ⟨S1, hcl1, hv1⟩ := hrv v rfl
  cases hv1.thunk hva hmem with
  | pending hpl hlo =>
    have hl : c.Lower A ⟨Φ, l⟩ ⟨Φ, e⟩ := by
      rcases he with rfl | rfl | rfl | rfl | ⟨cond, rfl⟩
      · exact (rf_part hS Φ _ l M hI rfl (by simp [Expr.IsGiven]) (by simp) (by simp [Expr.parts])).1
      · exact (rf_part hS Φ _ l M hI rfl (by simp [Expr.IsGiven]) (by simp) (by simp [Expr.parts])).1
      · exact (rf_part hS Φ _ l M hI rfl (by simp [Expr.IsGiven]) (by simp) (by simp [Expr.parts])).1
      · exact (rf_part hS Φ _ l M hI rfl (by simp [Expr.IsGiven]) (by simp) (by simp [Expr.parts])).1
      · exact (rf_operand hS Φ _ l cond M hI rfl).1
    exact ⟨c.lower_trans A hlo hl, hpl.rk hcl1⟩

/-- The value that forcing a ranked thunk gives is ranked, in a memo of ranked outcomes. -/
theorem Forces.rank {c : Ctx} {A : Annotations} {M : Memo} {S1 : Frame → Prop} {κ : Place}
    {t : Thunk} {rt : List Place} {v : Value} (hF : Forces M t rt (.val v))
    (hth : ThunkRk c A S1 κ t) (hcl1 : ∀ Ψ, S1 Ψ → FrameClosed c A S1 Ψ) (hM : MemoR c A M) :
    ∃ (S : Frame → Prop) (κ' : Place), (∀ Ψ, S Ψ → FrameClosed c A S Ψ) ∧ ValRk c A S κ' v := by
  cases hF with
  | ready =>
    cases hth with
    | ready h => exact ⟨S1, κ, hcl1, h⟩
  | pending hm =>
    obtain ⟨-, -, hrv⟩ := hM _ _ hm
    obtain ⟨S, hcl, hv⟩ := hrv v rfl
    exact ⟨S, _, hcl, hv⟩

theorem ValRk.inst_good {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ : Place} {j : Instance}
    (h : ValRk c A S κ (.inst j)) : S j.sizeFrame ∧ InstReq c j := by
  cases h with
  | inst h hr => exact ⟨h, hr⟩

/-- A member of the key of an element of the list that `unique` or `index` reads. -/
theorem rf_keyPlace {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (e l : Expr) (M : Memo) (hI : RInv c A M ⟨Φ, e⟩) (he : e = .unique l ∨ e = .index l)
    (v : Value) (ts : List Thunk) (t : Thunk) (rt : List Place) (j : Instance) (ps : List Place)
    (p : Place) (hm : M ⟨Φ, l⟩ = some (.val v)) (hva : v.asList? = some ts) (hmem : t ∈ ts)
    (hF : Forces M t rt (.val (.inst j))) (hps : keyPlaces c.prog j = some ps) (hp : p ∈ ps) :
    c.Lower A p ⟨Φ, e⟩ ∧ RkP c A p := by
  obtain ⟨hfr, hok, hrv⟩ := hI.2 _ _ hm
  obtain ⟨S1, hcl1, hv1⟩ := hrv v rfl
  have hsnd : SoundIn c A M := OkO.sound fun π' o ho => (hI.2 π' o ho).2.1
  refine ⟨Ctx.lower_keyPlace hS he hps hp hI.1.rk.2.1 ?_ hI.1.rk.1, ?_⟩
  · intro d Γ ns al E s hFT hocc hty hs
    have h1 := hok.1 d Γ al ns (.list E) hFT hocc hty
    obtain ⟨ts', hts', -, hth'⟩ := ValTy.asList h1
    rw [hva] at hts'
    cases hts'
    have hty' := infra.forcesTyped c A M Φ t (.elem E) 0 rt _ hsnd hF (hth' t hmem)
    exact (FKeyed.valty_inst hty' hs).2
  · obtain ⟨D, k, m, hD, hk, hm', rfl⟩ := keyPlaces_mem hps hp
    obtain ⟨S, κ', hcl, hv⟩ := Forces.rank hF (hv1.thunk hva hmem) hcl1 hI.2
    obtain ⟨hSj, -⟩ := hv.inst_good
    exact RkP.of_good (Ctx.tiedP_member hD hm' (hS.member_not_sizeOf hD hm'))
      (FrameRk.move ⟨S, hSj, hcl⟩ rfl rfl)

/-- The size of a unit in an instance that a factor of a unit has as its value. -/
theorem rf_unitSize {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (fs : List (Expr × Nat × Nat × Int)) (f : Expr × Nat × Nat × Int) (M : Memo)
    (hI : RInv c A M ⟨Φ, .unit fs⟩) (j : Instance) (hf : f ∈ fs)
    (hm : M ⟨Φ, f.1⟩ = some (.val (.inst j)))
    (hsz : ∃ (D : Definition) (e : Expr), c.prog.definitions[j.definition]? = some D ∧
      D.size f.2.1 f.2.2.1 = some e) :
    c.Lower A ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩ ⟨Φ, .unit fs⟩ ∧
      RkP c A ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩ := by
  obtain ⟨hfr, hok, hrv⟩ := hI.2 _ _ hm
  obtain ⟨S1, hcl1, hv1⟩ := hrv _ rfl
  obtain ⟨hSj, -⟩ := hv1.inst_good
  refine ⟨Ctx.lower_unitSize hS hf hI.1.rk.2.1 ?_ hsz hI.1.rk.1, ?_, ?_, ⟨S1, hSj, hcl1⟩⟩
  · intro d Γ ns al E s hFT hocc hty hs
    have h1 := hok.1 d Γ al ns (.elem E) hFT hocc hty
    exact (FKeyed.valty_inst h1 hs).2
  · obtain ⟨D, e, hD, he⟩ := hsz
    obtain ⟨t, htb, row, hr, h1, h2, -⟩ := Definition.size_mem he
    have hocc' : OccR c.prog A j.definition ⟨j.definition, []⟩ [] []
        j.sizeFrame.operators j.sizeFrame.owner (.sizeOf f.2.1 f.2.2.1) (.node 0 0 0 0 []) := by
      rw [← h1, ← h2]
      exact OccR.sizeOf hD htb hr
    exact ⟨_, _, j.definition, _, _, [], _, rfl, hocc', ⟨rfl, rfl⟩⟩
  · exact FrameRk.tiedTy (c := c) (A := A) (Φ := j.sizeFrame) ⟨S1, hSj, hcl1⟩ _

/-- The member of the instance that the operand of a projection has. -/
theorem rf_project {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (e : Expr) (l : Nat) (ds : Finset Nat) (ty : Ty) (M : Memo)
    (hI : RInv c A M ⟨Φ, .project e l ds ty⟩) (j : Instance) (D : Definition) (m : MemberDecl)
    (hm : M ⟨Φ, e⟩ = some (.val (.inst j))) (hD : c.prog.definitions[j.definition]? = some D)
    (hmem : D.member l = some m) :
    c.Lower A ⟨j.frame l, m.expr⟩ ⟨Φ, .project e l ds ty⟩ ∧ RkP c A ⟨j.frame l, m.expr⟩ := by
  obtain ⟨hfr, hok, hrv⟩ := hI.2 _ _ hm
  obtain ⟨S1, hcl1, hv1⟩ := hrv _ rfl
  obtain ⟨hSj, hreq⟩ := hv1.inst_good
  have hs := hS.member_not_sizeOf hD hmem
  refine ⟨Ctx.lower_project hS.planned.haccepted.hranked hS.intake hD hmem hs ?_ ?_ hI.1.rk.2.1 ?_
    hI.1.rk.1 (by simp [Place.Term]), ?_⟩
  · intro d Γ ns ops a hd hocc
    obtain ⟨T, hT⟩ := occTyped c A L d Γ ns _ a hS hocc.toOcc (by simp [Expr.IsSizeOf])
    obtain ⟨T', -, hP⟩ := Typed.principal hT
    cases hP with
    | project he => exact he
  · intro d Γ ns al hFT hocc hty
    have h1 := hok.1 d Γ al ns (.elem (.inst ds)) hFT hocc hty
    exact (FKeyed.valty_inst h1 (by simp [Elem.instDefs])).2
  · intro d Γ ns al hFT hocc hty
    have h1 := hok.1 d Γ al ns (.elem (.row j.definition)) hFT hocc hty
    cases h1 with
    | scalar h' => exact absurd h' (by simp [Value.OfElem])
    | row hi hd hr =>
      obtain ⟨D', m', jj, hD', hm', hty', hjj, hpath⟩ := hr
      have hp : j.path = Φ.instance.path ++ [.label m'.label, .position jj] := by
        rw [hpath]; rfl
      exact ⟨m'.label, jj, hp, hreq.1 _ _ _ hp⟩
  · exact RkP.of_good (Ctx.tiedP_member hD hmem hs) (FrameRk.move ⟨S1, hSj, hcl1⟩ rfl rfl)

end Lemma.Ir
